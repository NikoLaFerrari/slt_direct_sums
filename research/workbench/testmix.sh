set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 SLT_METHOD=highs-ipm
for entry in '0 35 0 10 feas' '36 39 0 10 feas' '40 40 0 9 feas' '40 40 10 10 feas'
do
  python -u mixlp.py $entry > "trialmix-${entry// /_}.log" 2>&1 &
done
wait
for entry in trialmix*.log;do echo $entry;tail -2 "$entry";done
