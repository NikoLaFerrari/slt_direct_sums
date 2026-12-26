#!/bin/bash
set -eu
cd -- "$(dirname -- "$0")"
exec env OMP_NUM_THREADS=1 OMP_THREAD_LIMIT=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 NUMEXPR_NUM_THREADS=1 nice -n 16 taskset -c 18,19 flock -n offline/batch.lock python -u laptop_batch.py >>offline/batch.log 2>&1
