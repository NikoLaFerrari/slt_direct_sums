set -eu
python charge_build.py
cat charge_template.cpp charge_main.cpp |clang-format >project/search/five_bit_charge.cpp
g++ -O3 -march=native -std=c++20 -Wall -Wextra -Wpedantic -pthread project/search/five_bit_charge.cpp -o checkcharge
