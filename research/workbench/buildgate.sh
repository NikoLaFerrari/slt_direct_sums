set -eu
cd project
for i in 1 2;do pdflatex -halt-on-error -interaction=nonstopmode gated_pairs.tex >../gatelog$i || { tail -24 ../gatelog$i;exit 1; };done
grep -iE 'warning|overfull|underfull|output written' ../gatelog2 || true
pdftotext -layout gated_pairs.pdf ../gate.txt
python - <<'PY'
for n,page in enumerate(open('../gate.txt').read().split('\f')):
 lines=[l.strip() for l in page.splitlines() if l.strip()]
 if lines:print(n+1,len(lines),len(page),lines[int(n>0)][:57],"..",lines[-2][:63])
PY
