set -eu
cd project
for i in 1 2;do pdflatex -halt-on-error -interaction=nonstopmode explicit_eight.tex >../exp8log$i || { tail -24 ../exp8log$i;exit 1; };done
grep -iE 'warning|overfull|underfull|output written' ../exp8log2 || true
pdftotext -layout explicit_eight.pdf ../exp8.txt
python - <<'PY'
for n,page in enumerate(open('../exp8.txt').read().split('\f')):
 lines=[l.strip() for l in page.splitlines() if l.strip()]
 if lines:print(n+1,len(lines),len(page),lines[int(n>0)][:57],"..",lines[-2][:63])
PY
