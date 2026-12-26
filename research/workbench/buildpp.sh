set -eu
cd project
for i in 1 2;do pdflatex -halt-on-error -interaction=nonstopmode private_partners.tex >../privatepllog$i || { tail -24 ../privatepllog$i;exit 1; };done
grep -iE 'warning|overfull|underfull|output written' ../privatepllog2 || true
pdftotext -layout private_partners.pdf ../privatepl.txt
python - <<'PY'
for n,page in enumerate(open('../privatepl.txt').read().split('\f')):
 lines=[l.strip() for l in page.splitlines() if l.strip()]
 if lines:print(n+1,len(lines),len(page),lines[int(n>0)][:57],"..",lines[-2][:63])
PY
