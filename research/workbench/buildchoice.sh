set -eu
cd project
for i in 1 2;do pdflatex -halt-on-error -interaction=nonstopmode choice_cubes.tex >../choicelog$i || { tail -24 ../choicelog$i;exit 1; };done
grep -iE 'warning|overfull|underfull|output written' ../choicelog2 || true
pdftotext -layout choice_cubes.pdf ../choice.txt
python - <<'PY'
for n,page in enumerate(open('../choice.txt').read().split('\f')):
 lines=[l.strip() for l in page.splitlines() if l.strip()]
 if lines:print(n+1,len(lines),len(page),lines[int(n>0)][:57],"..",lines[-2][:63])
PY
