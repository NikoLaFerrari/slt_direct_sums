set -eu
g++ -std=gnu++20 -O3 -march=native mixpricegen.cpp -o mixpricegen
./mixpricegen <ord3.txt >project/search/mixed_three_prices.txt
wc -l project/search/mixed_three_prices.txt
python mix3build.py
clang-format -i project/search/mixed_three.cpp
g++ -O3 -march=native -Wall -Wextra -Wpedantic -std=c++20 project/search/mixed_three.cpp -o chkmix3
./chkmix3 project/search/mixed_three_prices.txt >mixedtasks.txt 2>mix3validation.log
