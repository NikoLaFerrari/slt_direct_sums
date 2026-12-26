#include "project/search/five_bit_cube.hpp"
const Cube cube;
int main(){auto masks=cube.enumerate<6>();int t=0;for(auto &a:masks){for(auto x:a)cout<<t<<" "<<x<<"\n";t++;}}
