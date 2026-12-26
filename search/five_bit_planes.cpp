// Enumerate bit unions at one fixed tag in a three-tag, five-bit trace.
// Bit w of a Mask denotes binary word w. The rows written to stdout are
// (number of shattered triples, least mask under cube symmetries).
// The check of simultaneous planes at the end uses the separate SAT tests.
#include "five_bit_cube.hpp"

int main() {
  Cube cube;
  auto shapes = cube.enumerate();
  const int counts[] = {2, 22, 130, 623, 1218};
  for (int t = 0; t <= 4; ++t) {
    cerr << t << " shattered triples: " << shapes[t].size() << " orbits\n";
    assert(shapes[t].size() == unsigned(counts[t]));
    if (t < 4)
      for (Mask m : shapes[t])
        cout << t << " " << m << "\n";
  }
  cube.check_last(shapes);
}
