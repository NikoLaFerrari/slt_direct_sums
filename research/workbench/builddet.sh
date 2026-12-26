set -eu
cd project
for i in 1 2;do pdflatex -halt-on-error -interaction=nonstopmode orbit_determinant.tex >../detglog$i || { tail -24 ../detglog$i;exit 1; };done
grep -iE 'warning|overfull|underfull|output written' ../detglog2 || true
pdftotext -layout orbit_determinant.pdf ../detg.txt
python - <<'PY'
for n,page in enumerate(open('../detg.txt').read().split('\f')):
 lines=[l.strip() for l in page.splitlines() if l.strip()]
 if lines:print(n+1,len(lines),len(page),lines[int(n>0)][:57],"..",lines[-2][:63])
PY
