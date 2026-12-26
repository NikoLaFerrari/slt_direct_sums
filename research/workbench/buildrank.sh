set -eu
cd project
for i in 1 2;do pdflatex -halt-on-error -interaction=nonstopmode cross_rank_ds.tex >../ranklog$i || { tail -24 ../ranklog$i;exit 1; };done
grep -iE 'warning|overfull|underfull|output written' ../ranklog2 || true
pdftotext -layout cross_rank_ds.pdf ../rank.txt
python - <<'PY'
for n,page in enumerate(open('../rank.txt').read().split('\f')):
 lines=[l.strip() for l in page.splitlines() if l.strip()]
 if lines:print(n+1,len(lines),len(page),lines[int(n>0)][:57],"..",lines[-2][:63])
PY
