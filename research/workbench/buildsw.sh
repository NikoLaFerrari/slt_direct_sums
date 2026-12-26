set -eu
cd project
for i in 1 2;do pdflatex -halt-on-error -interaction=nonstopmode switch_graphs.tex >../swglog$i || { tail -24 ../swglog$i;exit 1; };done
grep -iE 'warning|overfull|underfull|output written' ../swglog2 || true
pdftotext -layout switch_graphs.pdf ../swg.txt
python - <<'PY'
for n,page in enumerate(open('../swg.txt').read().split('\f')):
 lines=[l.strip() for l in page.splitlines() if l.strip()]
 if lines:print(n+1,len(lines),len(page),lines[int(n>0)][:57],"..",lines[-2][:63])
PY
