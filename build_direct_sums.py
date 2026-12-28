#!/usr/bin/env python3
r"""Build both editions of tex/direct_sums.tex with pdfLaTeX and qpdf (JSON v2).

The short edition is ordinary LaTeX. For the collected edition, the \record
lines in the same source give the order of the papers. Assemble the original
PDF pages at native size, keeping their local links, and add running folios
with a link back to each catalogue entry. Only the standard library is used.
"""
import base64
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
NAME = "direct_sums"
FULL = NAME + "_collected"
TEX = ROOT / "tex"
PDF = ROOT / "pdf"
SOURCE = TEX / (NAME + ".tex")


def run(*args, cwd=ROOT, env=None):
    task = subprocess.run(args, cwd=cwd, env=env, text=True, errors="replace",
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if task.returncode:
        raise RuntimeError(f"{args[0]} exited with {task.returncode}\n{task.stdout[-2400:]}")
    return task.stdout


def require(test, message):
    if not test:
        raise ValueError(message)


def compile_master(temp, collected=False):
    name = FULL if collected else NAME
    source = (r"\def\Collected{1}" if collected else "") + r"\input{direct_sums.tex}"
    # A clean auxiliary directory keeps stale references out of both editions.
    # The source is self-contained. Searching the project root for inputs
    # would let an old .aux from a standalone build shadow this run's labels.
    env = dict(os.environ, TEXINPUTS="."+os.pathsep)
    for _ in range(4):
        run("pdflatex", "-interaction=nonstopmode", "-halt-on-error",
            "-file-line-error", "-no-shell-escape", "-jobname="+name, source,
            cwd=temp, env=env)
        log = (temp / (name+".log")).read_text(errors="replace")
        if "Rerun" not in log and "rerun" not in log and "undefined references" not in log:
            break
    issues = [line for line in log.splitlines() if any(token in line for token in
              ("Overfull", "undefined references", "multiply defined", "LaTeX Warning:",
               "pdfTeX warning", "Package hyperref Warning:", "Missing character:", "Rerun to"))]
    require(not issues, name+" LaTeX diagnostics\n"+"\n".join(issues[:32]))
    return temp / (name+".pdf")


def read_pdf(path):
    return json.loads(run("qpdf", "--json=2", "--json-key=pages", "--json-key=outlines",
                          "--json-key=qpdf", path))


def resolve(objects, obj):
    if isinstance(obj, str) and obj.endswith(" R"):
        return objects["obj:"+obj]["value"]
    return obj


def destinations(objects):
    result = {}
    root = resolve(objects, objects["trailer"]["value"]["/Root"])
    names = resolve(objects, root.get("/Names", {}))

    def visit(node):
        node = resolve(objects, node)
        if "/Names" in node:
            entries = node["/Names"]
            for name, ref in zip(entries[::2], entries[1::2]):
                result[name] = resolve(objects, ref)["/D"]
        for sub in node.get("/Kids", []):
            visit(sub)
    if "/Dests" in names:
        visit(names["/Dests"])
    return result


def outlines(items):
    for entry in items:
        yield entry
        yield from outlines(entry["kids"])


def page_refs(pdf):
    return [p["object"] for p in pdf["pages"]]


def check(path, n):
    run("qpdf", "--check", path)
    pdf = read_pdf(path)
    objects = pdf["qpdf"][1]
    dests = destinations(objects)
    pages = set(page_refs(pdf))
    require(len(pages) == n, f"Bad page count in {path.name}")
    marks = list(outlines(pdf["outlines"]))
    for mark in marks:
        require(mark["dest"] and mark["dest"][0] in pages, "Invalid bookmark "+mark["title"])
    count = 0
    for p in pages:
        page = resolve(objects, p)
        for ref in resolve(objects, page.get("/Annots", [])):
            annotation = resolve(objects, ref)
            if annotation.get("/Subtype") != "/Link":
                continue
            action = resolve(objects, annotation.get("/A", {}))
            if action.get("/S") in ("/URI", "/GoToR"):
                continue
            target = action.get("/D", annotation.get("/Dest"))
            if isinstance(target, str):
                target = dests.get(target)
            require(target and target[0] in pages, f"Dangling link {ref} in {path.name}")
            count += 1
    print(f"{path.name}  {n} pages, {len(marks)} bookmarks, {count} internal links", flush=True)


def collect(temp, front, papers, guide_pages):
    flat = temp / "merged.pdf"
    run("qpdf", front, "--pages", ".", *(p for p, _ in papers), "--", flat)
    pdf = read_pdf(flat)
    info, obj = pdf["qpdf"]
    changes = {}
    pages = page_refs(pdf)
    dests = destinations(obj)
    serial = info["maxobjectid"]

    def add(data, stream=False):
        nonlocal serial
        serial += 1
        ref = f"{serial} 0 R"
        if stream:
            record = {"stream": {"dict": {}, "data": base64.b64encode(data).decode("ascii")}}
        else:
            record = {"value": data}
        changes["obj:"+ref] = record
        return ref

    def edit(ref):
        changes["obj:"+ref] = obj["obj:"+ref]
        return resolve(obj, ref)

    def convert(dest, lookup):
        require(dest and dest[0] in lookup, "Unresolved destination "+str(dest))
        return [lookup[dest[0]], *dest[1:]]

    def attach(parent, entry, children, lookup):
        """Install the paper's original outline as a collapsed subtree."""
        if not children:
            return 0
        items = [{"/Parent": parent, "/Title": "u:"+item["title"],
                  "/Dest": convert(item["dest"], lookup)} for item in children]
        refs = [add(d) for d in items]
        entry.update({"/First": refs[0], "/Last": refs[-1], "/Count": -len(items)})
        for i, (child, data, ref) in enumerate(zip(children, items, refs)):
            if i:
                data["/Prev"] = refs[i-1]
            if i+1 < len(items):
                data["/Next"] = refs[i+1]
            attach(ref, data, child["kids"], lookup)

    # The paper targets in the front matter start at their catalogue entries.
    # Retain those locations for the return links before redirecting the targets.
    marks = {}
    for mark in outlines(pdf["outlines"]):
        entry = resolve(obj, mark["object"])
        target = resolve(obj, entry.get("/A", {})).get("/D", entry.get("/Dest"))
        if isinstance(target, str) and target.startswith("u:paper."):
            marks[target] = mark["object"]
    font = add({"/Type": "/Font", "/Subtype": "/Type1", "/BaseFont": "/Helvetica"})
    start = guide_pages
    restored = 0
    for index, (path, size) in enumerate(papers, 1):
        key = "u:paper."+path.stem
        require(key in marks and key in dests, "Missing destination or outline for "+path.stem)
        back = list(dests[key])
        # Locate the actual dictionary in the named-destination tree.
        dests[key][:] = [pages[start], "/Fit"]
        for ref, data in obj.items():
            value = data.get("value")
            if isinstance(value, dict) and value.get("/D") is dests[key]:
                changes[ref] = data
                break
        else:
            raise ValueError("Embedded destination "+path.stem)
        original = read_pdf(path)
        lookup = dict(zip(page_refs(original), pages[start:start+size]))
        require(len(lookup) == size, f"Changed page count in {path.name}")
        local = destinations(original["qpdf"][1])
        attach(marks[key], edit(marks[key]), original["outlines"], lookup)
        for i in range(start, start+size):
            page = edit(pages[i])
            annots = list(resolve(obj, page.get("/Annots", [])))
            for ref in annots:
                annotation = edit(ref) if isinstance(ref, str) else ref
                if annotation.get("/Subtype") != "/Link":
                    continue
                raw = annotation.get("/A", {})
                action = edit(raw) if isinstance(raw, str) else raw
                if action.get("/S") in ("/URI", "/GoToR"):
                    continue
                container, field = (action, "/D") if action else (annotation, "/Dest")
                name = container.get(field)
                if isinstance(name, str):
                    require(name in local, f"Missing {name} in {path.name}")
                    container[field] = convert(local[name], lookup)
                    restored += 1

            # A small linked folio in the outer margin, below the original footer.
            res = dict(resolve(obj, page["/Resources"]))
            res["/Font"] = {**resolve(obj, res.get("/Font", {})), "/DSIndex": font}
            page["/Resources"] = res
            txt = f"{i+1}   /   PAPER {index:02}    +    CATALOGUE"
            content = f"q 0.1 0.33 0.36 rg BT /DSIndex 7 Tf 25 15 Td ({txt}) Tj ET Q\n"
            old = page["/Contents"]
            page["/Contents"] = (old if isinstance(old, list) else [old]) + [add(content.encode(), True)]
            annots.append(add({"/Type": "/Annot", "/Subtype": "/Link",
                               "/Rect": [20, 10, 161, 26], "/Border": [0, 0, 0],
                               "/A": {"/S": "/GoTo", "/D": back}}))
            page["/Annots"] = annots
        start += size
    require(start == len(pages), "Incomplete merge")
    info["maxobjectid"] = serial
    updates = temp / "links.json"
    updates.write_text(json.dumps({"qpdf": [info, changes]}))
    result = temp / "published" / (FULL+".pdf")
    run("qpdf", flat, "--update-from-json="+str(updates), "--object-streams=generate", result)
    print(f"Collected {len(papers)} papers with {restored} original cross-references")
    check(result, start)
    # Check that every index entry maps to the correct opening page, even after
    # qpdf has renumbered the objects when writing the new file.
    final = read_pdf(result)
    final_pages = page_refs(final)
    final_dests = destinations(final["qpdf"][1])
    start = guide_pages
    for path, size in papers:
        require(final_dests["u:paper."+path.stem][0] == final_pages[start],
                "Incorrect opening page for "+path.name)
        start += size
    return result


def paper_index(source):
    """Pair papers with sources in the order of the master catalogue."""
    lines = [
        "<!-- Generated from tex/direct_sums.tex by build_direct_sums.py. -->",
        "# Direct sums in learning theory",
        "",
        "[Six-paper audit](headline_audit.pdf) · [Overview](direct_sums.pdf) · "
        "[Collected papers](direct_sums_collected.pdf) · "
        "[Master source](../tex/direct_sums.tex) · [Project guide](../README.md)",
        "",
        "The numbering follows the collected edition. Each title opens the PDF.",
    ]
    n = 0
    for line in source.splitlines():
        section = re.match(r"^\\pg(?:\[0\])?\{[^}]+\}\{Paper catalogue\}\{(.+)\}$", line)
        if section:
            lines.extend(["", "## " + section[1], "", "| No. | Paper | Source |", "| ---: | --- | --- |"])
        paper = re.match(r"^\\record\{([a-z0-9_]+)\}\{([^{}]*)", line)
        if paper:
            n += 1
            stem, title = paper.groups()
            title = title.replace("--", "–").replace("|", r"\|")
            link = f"[TeX](../tex/{stem}.tex)" if (TEX / (stem + ".tex")).exists() else "—"
            lines.append(f"| {n} | [{title}]({stem}.pdf) | {link} |")
    lines.extend(["", "## Other documents", ""])
    if (PDF / "opencode_review.pdf").exists():
        lines.append("- [Historical review from 24 December 2026](opencode_review.pdf) "
                     "([source](../tex/opencode_review.tex)). See the "
                     "[audit](headline_audit.pdf) for a correction on Q1.")
    if (PDF / "colt2024.pdf").exists():
        lines.append("- [Original COLT 2024 questions](colt2024.pdf)")
    return "\n".join(lines) + "\n"


def main():
    source = SOURCE.read_text()
    stems = re.findall(r"^\\record\{([a-z0-9_]+)\}", source, re.M)
    require(stems and len(stems) == len(set(stems)), "Missing or duplicate catalogue entries")
    omitted = {p.stem for p in TEX.glob("*.tex") if p.stem != NAME and
               (PDF / (p.stem + ".pdf")).exists()} - set(stems)
    if omitted:
        print("Outside catalogue", ", ".join(sorted(omitted)))
    with tempfile.TemporaryDirectory(prefix=".direct-sums-", dir=ROOT) as folder:
        temp = Path(folder)
        (temp / "published").mkdir()
        (temp / SOURCE.name).write_text(source)
        short = compile_master(temp)
        n = int(run("qpdf", "--show-npages", short))
        check(short, n)
        papers = []
        first = n+1
        with (temp / "starts.tex").open("w") as out:
            for stem in stems:
                path = PDF / (stem+".pdf")
                size = int(run("qpdf", "--show-npages", path))
                papers.append((path, size))
                print(r"\expandafter\def\csname first-"+stem+r"\endcsname{"+str(first)+"}", file=out)
                first += size
            print(r"\def\TotalPages{"+str(first-1)+"}", file=out)
        front = compile_master(temp, collected=True)
        require(int(run("qpdf", "--show-npages", front)) == n, "Front matter changed length")
        full = collect(temp, front, papers, n)
        index = temp / "README.md"
        index.write_text(paper_index(source), encoding="utf-8")
        # No publication until both editions pass all checks.
        for item in (short, full, index):
            os.replace(item, PDF / item.name)


if __name__ == "__main__":
    main()
