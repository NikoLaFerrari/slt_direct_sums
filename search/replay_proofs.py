"""Regenerate the claimed CNFs byte for byte and replay every archived DRAT proof."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import tarfile
import tempfile
from pure_support import encode_support


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def regenerate_marginal(row, cnf):
    encode_support(row["shape"], row["support"], cnf, row["strengthen"],
                   binary_cap=row.get("binary_cap"))


def replay(checker, archive, manifest, regenerate=regenerate_marginal):
    with tarfile.open(archive, "r|xz") as bundle, tempfile.TemporaryDirectory() as tmp:
        tmp=Path(tmp)
        seen=set()
        records={r["proof"]:r for r in json.loads(manifest.read_text())}
        for member in bundle:
            row=records[member.name]
            assert member.isfile() and member.name not in seen
            seen.add(member.name)
            cnf=tmp/"input.cnf"
            proof=tmp/"input.drat"
            regenerate(row, cnf)
            if digest(cnf)!=row["cnf_sha256"]:
                raise RuntimeError(f"CNF differs for {member.name}")
            with proof.open("wb") as out:
                shutil.copyfileobj(bundle.extractfile(member),out)
            if digest(proof)!=row["drat_sha256"]:
                raise RuntimeError(f"proof differs for {member.name}")
            result=subprocess.run([checker,str(cnf),str(proof)],capture_output=True,text=True)
            if result.returncode or "s VERIFIED" not in result.stdout.splitlines():
                raise RuntimeError(result.stdout+result.stderr)
            print(f"Verified {member.name}",flush=True)
        if seen!=records.keys():
            raise RuntimeError("archive is incomplete")

if __name__=="__main__":
    base=Path(__file__).resolve().parent
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checker",type=Path,help="path to the drat-trim executable")
    args=parser.parse_args()
    replay(str(args.checker.resolve()),base/"certificates.tar.xz",base/"certificates.json")
