set -eu
cd project
for i in 1 2;do pdflatex -halt-on-error -interaction=nonstopmode independent_shifts.tex >../shiftlog$i || { tail -24 ../shiftlog$i;exit 1; };done
grep -iE 'warning|overfull|underfull|output written' ../shiftlog2 || true
pdftotext -layout independent_shifts.pdf ../shift.txt
python - <<'PY'
for n,page in enumerate(open('../shift.txt').read().split('\f')):
 lines=[l.strip() for l in page.splitlines() if l.strip()]
 if lines:print(n+1,len(lines),len(page),lines[int(n>0)][:57],"..",lines[-2][:63])
PY
