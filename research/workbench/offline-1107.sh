set -euo pipefail
export LC_ALL=C.UTF-8
dir=$1
cd -- "$dir"
printf '%s\n' "$dir"
date -u
sha256sum --quiet --check manifest.sha256
echo 'The SHA-256 manifest matches.'
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
tar -xzf lean-3.51.1-linux.tar.gz -C "$tmp"
for file in check_diagonals check_profile check_compression check_hidden check_all_products check_rank check_many check; do
  echo "Replaying $file"
  bash "lean/$file.sh" "$tmp/lean-3.51.1-linux/bin"
done
for file in erasure_widths all_widths width_three compression_powers joint_widths list_prediction gated_pairs; do
  echo "Testing $file"
  python -B "search/$file.py"
done
sha256sum --quiet --check manifest.sha256
date -u
echo 'All eight Lean exports and all seven Python test programs passed.'
