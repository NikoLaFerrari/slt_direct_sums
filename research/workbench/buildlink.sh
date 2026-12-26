set -eu
cd project
for i in 1 2;do pdflatex -halt-on-error -interaction=nonstopmode six_input_cycles.tex >../linkglog$i || { tail -24 ../linkglog$i;exit 1; };done
grep -iE 'warning|overfull|underfull|output written' ../linkglog2 || true
pdftotext -layout six_input_cycles.pdf ../linkg.txt
python - <<'PY'
for n,page in enumerate(open('../linkg.txt').read().split('\f')):
 lines=[l.strip() for l in page.splitlines() if l.strip()]
 if lines:print(n+1,len(lines),len(page),lines[int(n>0)][:57],"..",lines[-2][:63])
PY
