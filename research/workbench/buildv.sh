set -eu
cd project
for i in 1 2;do pdflatex -halt-on-error -interaction=nonstopmode volume_four.tex >../volfourlog$i || { tail -24 ../volfourlog$i;exit 1; };done
grep -iE 'warning|overfull|underfull|output written' ../volfourlog2 || true
pdftotext -layout volume_four.pdf ../volfour.txt
python - <<'PY'
for n,page in enumerate(open('../volfour.txt').read().split('\f')):
 lines=[l.strip() for l in page.splitlines() if l.strip()]
 if lines:print(n+1,len(lines),len(page),lines[int(n>0)][:57],"..",lines[-2][:63])
PY
