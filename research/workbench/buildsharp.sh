set -eu
cd project
for i in 1 2;do pdflatex -halt-on-error -interaction=nonstopmode sharp_ds_products.tex >../sharplog$i || { tail -24 ../sharplog$i;exit 1; };done
grep -iE 'warning|overfull|underfull|output written' ../sharplog2 || true
pdftotext -layout sharp_ds_products.pdf ../sharp.txt
python - <<'PY'
for n,page in enumerate(open('../sharp.txt').read().split('\f')):
 lines=[l.strip() for l in page.splitlines() if l.strip()]
 if lines:print(n+1,len(lines),len(page),lines[int(n>0)][:57],"..",lines[-2][:63])
PY
