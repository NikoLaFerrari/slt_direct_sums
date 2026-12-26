set -eu
cd project
for i in 1 2;do pdflatex -halt-on-error -interaction=nonstopmode many_ds_products.tex >../manylog$i || { tail -24 ../manylog$i;exit 1; };done
grep -iE 'warning|overfull|underfull|output written' ../manylog2 || true
pdftotext -layout many_ds_products.pdf ../many.txt
python - <<'PY'
for n,page in enumerate(open('../many.txt').read().split('\f')):
 lines=[l.strip() for l in page.splitlines() if l.strip()]
 if lines:print(n+1,len(lines),len(page),lines[int(n>0)][:57],"..",lines[-2][:63])
PY
