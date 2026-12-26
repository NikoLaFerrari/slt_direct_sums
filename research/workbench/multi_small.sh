set -eu
for mode in spr5 spr sp spg spq spz spg5 spqg spr5g
do
  [ -f lxsm${mode}-0.log ] && continue
  env SLT_METHOD=highs-ipm SLT_SECONDS=75 python -u sixsmall.py "$mode" 0 > lxsm${mode}-0.log
  echo "$mode $(grep 'HiGHS' lxsm${mode}-0.log)"
done
