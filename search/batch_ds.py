"""Resumable, resource-bounded search for the eight-position product witness."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess
import tempfile
import time
from search_ds import encode, model_rows, verify


def search(index, profile, args):
    result_path = args.output / f"profile-{index:04d}.json"
    spec = {"mode":"joint", "rank":3, "profile":profile, "pair_filters":args.pair_filters}
    if result_path.exists():
        previous = json.loads(result_path.read_text())
        if previous["profile"] != profile or previous.get("pair_filters",False)!=args.pair_filters:
            raise ValueError(f"profile list changed at index {index}")
        if previous["status"] in ("SAT", "UNSAT") or previous["budget_seconds"] >= args.seconds:
            return previous["status"]
    with tempfile.TemporaryDirectory(dir=args.output) as tmp:
        tmp = Path(tmp)
        cnf, log = tmp/"instance.cnf", tmp/"solver.log"
        stats = encode(spec, cnf)
        command = [str(args.solver.resolve()), "-t", str(args.seconds), str(cnf)]
        if args.proofs:
            command.append(str(tmp/"proof.drat"))
        start = time.monotonic()
        try:
            with log.open("w") as stream:
                run = subprocess.run(command,stdout=stream,stderr=subprocess.STDOUT,
                                     timeout=args.seconds+15)
            code = run.returncode
        except subprocess.TimeoutExpired:
            code = None
        elapsed = time.monotonic()-start
        status = {10:"SAT",20:"UNSAT",0:"UNKNOWN",None:"UNKNOWN"}.get(code)
        if status is None or (code == 0 and not any("UNKNOWN" in l for l in log.read_text().splitlines())):
            raise RuntimeError(f"solver failed with exit {code}: {log.read_text()[-500:]}")
        result = dict(index=index, profile=profile, budget_seconds=args.seconds,
                      pair_filters=args.pair_filters, solver_seconds=round(elapsed,3), status=status, rows_variables_clauses=stats)
        if status=="SAT":
            rows = model_rows(spec,log)
            if not verify(spec,rows):
                raise RuntimeError("model failed the independent pseudocube and dimension checks")
            result["witness"]=rows
        if status=="UNSAT" and args.proofs:
            (tmp/"proof.drat").replace(args.output/f"profile-{index:04d}.drat")
        scratch = result_path.with_suffix(".partial")
        scratch.write_text(json.dumps(result,separators=(",",":"))+"\n")
        scratch.replace(result_path)
        return status


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("profiles",type=Path)
    p.add_argument("output",type=Path)
    p.add_argument("--solver", required=True, type=Path)
    p.add_argument("--seconds",type=int,default=30)
    p.add_argument("--jobs",type=int,default=2)
    p.add_argument("--proofs",action="store_true",help="save a DRAT file for each UNSAT result")
    p.add_argument("--pair-filters",action="store_true",help="add the eight-input degree-two chain and pure-pair constraints")
    args=p.parse_args()
    if args.seconds<1 or args.jobs<1:p.error("time budget and jobs must be positive")
    args.output.mkdir(parents=True,exist_ok=True)
    profiles=json.loads(args.profiles.read_text())
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        results=pool.map(lambda item: search(*item,args), enumerate(profiles))
        from collections import Counter
        counts=Counter()
        for i,status in enumerate(results,1):
            counts[status]+=1
            if i%10==0 or i==len(profiles):print(f"{i}/{len(profiles)} {dict(counts)}",flush=True)
