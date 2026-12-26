set -eu
python update_tex.py
cd project
pdflatex -halt-on-error -interaction=nonstopmode ds_product_witnesses.tex > ../texlog1
pdflatex -halt-on-error -interaction=nonstopmode ds_product_witnesses.tex > ../texlog2
grep -iE 'warning|overfull|underfull|output written' ../texlog2 || true
pdfinfo ds_product_witnesses.pdf |grep -E 'Pages|size'
pdftotext -layout ds_product_witnesses.pdf ../note.txt
python - <<'PY'
for n,page in enumerate(open('../note.txt').read().split('\f')):
 if page.strip():print(n+1,len(page),page.strip().splitlines()[0][:64])
PY
