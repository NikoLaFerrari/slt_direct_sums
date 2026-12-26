set -eu
cd project
for i in 1 2;do pdflatex -halt-on-error -interaction=nonstopmode linear_lifts.tex >../liftslog$i || { tail -24 ../liftslog$i;exit 1; };done
grep -iE 'warning|overfull|underfull|output written' ../liftslog2 || true
pdftotext -layout linear_lifts.pdf ../lifts.txt
python - <<'PY'
for n,page in enumerate(open('../lifts.txt').read().split('\f')):
 lines=[l.strip() for l in page.splitlines() if l.strip()]
 if lines:print(n+1,len(lines),len(page),lines[int(n>0)][:57],"..",lines[-2][:63])
PY
