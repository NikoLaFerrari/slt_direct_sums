set -eu
cd project
for i in 1 2;do pdflatex -halt-on-error -interaction=nonstopmode four_color_pairs.tex >../quadlog$i || { tail -24 ../quadlog$i;exit 1; };done
grep -iE 'warning|overfull|underfull|output written' ../quadlog2 || true
pdftotext -layout four_color_pairs.pdf ../quad.txt
python - <<'PY'
for n,page in enumerate(open('../quad.txt').read().split('\f')):
 lines=[l.strip() for l in page.splitlines() if l.strip()]
 if lines:print(n+1,len(lines),len(page),lines[int(n>0)][:57],"..",lines[-2][:63])
PY
