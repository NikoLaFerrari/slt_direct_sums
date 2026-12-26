set -eu
cd project
for i in 1 2;do pdflatex -halt-on-error -interaction=nonstopmode compression_powers.tex >../profilelog$i || { tail -24 ../profilelog$i;exit 1; };done
grep -iE 'warning|overfull|underfull|output written' ../profilelog2 || true
pdftotext -layout compression_powers.pdf ../profile.txt
python - <<'PY'
for n,page in enumerate(open('../profile.txt').read().split('\f')):
 lines=[l.strip() for l in page.splitlines() if l.strip()]
 if lines:print(n+1,len(lines),len(page),lines[int(n>0)][:57],"..",lines[-2][:63])
PY
