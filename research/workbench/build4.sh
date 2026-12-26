set -eu
cd project
for i in 1 2;do pdflatex -halt-on-error -interaction=nonstopmode four_label_bound.tex >../fourlog$i || { tail -24 ../fourlog$i;exit 1; };done
grep -iE 'warning|overfull|underfull|output written' ../fourlog2 || true
pdftotext -layout four_label_bound.pdf ../four.txt
python - <<'PY'
for n,page in enumerate(open('../four.txt').read().split('\f')):
 lines=[l.strip() for l in page.splitlines() if l.strip()]
 if lines:print(n+1,len(lines),len(page),lines[int(n>0)][:57],"..",lines[-2][:63])
PY
