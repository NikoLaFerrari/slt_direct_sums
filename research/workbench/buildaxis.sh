set -eu
cd project
for i in 1 2;do pdflatex -halt-on-error -interaction=nonstopmode compression_by_diagonals.tex >../axislog$i || { tail -24 ../axislog$i;exit 1; };done
grep -iE 'warning|overfull|underfull|output written' ../axislog2 || true
pdftotext -layout compression_by_diagonals.pdf ../axis.txt
python - <<'PY'
for n,page in enumerate(open('../axis.txt').read().split('\f')):
 lines=[l.strip() for l in page.splitlines() if l.strip()]
 if lines:print(n+1,len(lines),len(page),lines[int(n>0)][:57],"..",lines[-2][:63])
PY
