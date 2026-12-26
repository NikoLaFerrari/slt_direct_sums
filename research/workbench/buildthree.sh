set -eu
cd project
for i in 1 2;do pdflatex -halt-on-error -interaction=nonstopmode three_tags.tex >../threelog$i || { tail -24 ../threelog$i;exit 1; };done
grep -iE 'warning|overfull|underfull|output written' ../threelog2 || true
pdftotext -layout three_tags.pdf ../three.txt
python - <<'PY'
for n,page in enumerate(open('../three.txt').read().split('\f')):
 lines=[l.strip() for l in page.splitlines() if l.strip()]
 if lines:print(n+1,len(lines),len(page),lines[int(n>0)][:57],"..",lines[-2][:63])
PY
