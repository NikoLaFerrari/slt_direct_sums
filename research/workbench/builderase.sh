set -eu
cd project
for i in 1 2;do pdflatex -halt-on-error -interaction=nonstopmode finite_label_compression.tex >../eraselog$i || { tail -24 ../eraselog$i;exit 1; };done
grep -iE 'warning|overfull|underfull|output written' ../eraselog2 || true
pdftotext -layout finite_label_compression.pdf ../erase.txt
python - <<'PY'
for n,page in enumerate(open('../erase.txt').read().split('\f')):
 lines=[l.strip() for l in page.splitlines() if l.strip()]
 if lines:print(n+1,len(lines),len(page),lines[int(n>0)][:57],"..",lines[-2][:63])
PY
