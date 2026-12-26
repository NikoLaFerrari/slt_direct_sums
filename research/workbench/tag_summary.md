## A two-tag construction

The [eight-page proof](two_tag_construction.pdf) and [LaTeX source](two_tag_construction.tex) give an explicit solution to the local problem on pages 23, 24 and 28 of the consolidated note. The 186-row class uses two three-valued tags and three four-valued ordinary inputs. Its dimension is three, every ordinary move works, and every positive triple has both tag moves. Thirteen integers specify the construction.

A 3,720-row class on eight inputs obtained from these layers has dimension three. Its square shatters all six aligned ordinary inputs together with any of the four ordered tag pairs. Both factors vary at every retained input. The seven-input witnesses have 204,020 to 208,080 rows. The square has dimension exactly seven because in this particular joining rule fixing either tag confines the ordinary variation to three positions. Allowing extra ordinary positions at fixed tag values is the next construction problem.

A second [172-row example](two_tag_construction.pdf#page=7) gives at least four moves at every row. Seventy-five rows are forced in every nonempty subtable with that property. Eight of them project to a binary cube. This excludes every extension by one extra input with at least five moves per row and dimension three, even with arbitrarily many labels on that input. The consolidated note gives a test for any number of additional inputs.

```sh
python search/construct.py --test
python search/two_tag_construction.py --full
```

The Python checks need only the standard library. The second command also tests the 172- and 178-row variants and all five full product cores. The optional generator uses simulated annealing and a bit representation of four-valued lines. Run it with a single CPU thread. Its output is a sequence of improved assignments in JSON Lines format. The final assignment from the recorded GCC run gives the table in the note after renaming positive labels on the middle ordinary input by the cycle 1 to 2 to 3 to 1. Random-library implementations may produce different trajectories. The proof can be checked directly from the displayed table.

```sh
c++ -O3 -std=c++20 -march=native search/find_two_tag.cpp -o /tmp/find_two_tag
/tmp/find_two_tag > /tmp/tag_assignments.jsonl
```

