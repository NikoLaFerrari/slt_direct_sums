set -eu
cd project
for i in 1 2;do pdflatex -halt-on-error -interaction=nonstopmode sparse_compression.tex >../sparselog$i || { tail -24 ../sparselog$i;exit 1; };done
grep -iE 'warning|overfull|underfull|output written' ../sparselog2 || true
pdftotext -layout sparse_compression.pdf ../sparse.txt
python - <<'PY'
for n,page in enumerate(open('../sparse.txt').read().split('\f')):
 lines=[l.strip() for l in page.splitlines() if l.strip()]
 if lines:print(n+1,len(lines),len(page),lines[int(n>0)][:57],"..",lines[-2][:63])
PY
