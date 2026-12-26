set -eu
cd project
for i in 1 2;do pdflatex -halt-on-error -interaction=nonstopmode two_tag_construction.tex >../twotaglog$i || { tail -24 ../twotaglog$i;exit 1; };done
grep -iE 'warning|overfull|underfull|output written' ../twotaglog2 || true
pdftotext -layout two_tag_construction.pdf ../twotag.txt
python - <<'PY'
for n,page in enumerate(open('../twotag.txt').read().split('\f')):
 lines=[l.strip() for l in page.splitlines() if l.strip()]
 if lines:print(n+1,len(lines),len(page),lines[int(n>0)][:57],"..",lines[-2][:63])
PY
