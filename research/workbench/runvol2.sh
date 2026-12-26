set -eu
for s in 444 445 446 455 456 466 555 556 566 666
do
  python -u project/search/check_volume.py --all-layers --shape "$s" > "altcheck-$s.log" 2>&1 &
done
wait
cat altcheck-???.log
