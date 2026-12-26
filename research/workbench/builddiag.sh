set -eu
cd project
for i in 1 2;do pdflatex -halt-on-error -interaction=nonstopmode transition_diagrams.tex >../diaglog$i || { tail -24 ../diaglog$i;exit 1; };done
grep -iE 'warning|overfull|underfull|output written' ../diaglog2 || true
pdftotext -layout transition_diagrams.pdf ../diag.txt
python - <<'PY'
for n,page in enumerate(open('../diag.txt').read().split('\f')):
 lines=[l.strip() for l in page.splitlines() if l.strip()]
 if lines:print(n+1,len(lines),len(page),lines[int(n>0)][:57],"..",lines[-2][:63])
PY
