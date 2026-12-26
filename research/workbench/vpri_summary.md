## Two tags and one private input

[Two tags and one private input](private_input.pdf) and the [LaTeX source](private_input.tex) supply two tables with ordinary inputs X,Y, tags A,B and a private input Z. X,Y,Z always move. The tags must also move when both ordinary labels are positive. Both tables have dimension three. For every finite group of order q at least two the sizes are 156 q³ and 164 q³. For q equal to two, these are 1,248 and 1,312 rows and both are minimal under row deletion for those moves.

Placing the ordinary labels in two of four slots would give an eight-input product if each missing tag move could swap an assigned zero into either unused slot while preserving dimension. A move requested at a positive label forces extra moves at zero in a four-input projection. The first example fails this test. The second passes this test but is ruled out by combining pairs of copies. Just the moves at tag A above the two base words 01112 and 03102 force dimension four, even when some moves preserve assignments and others displace a zero. These statements use the placement model on page 7.

[The checker](search/private_input.py) includes the boxes and the two subgroup tables. The optional test constructs both examples over the groups of orders 2, 3 and the symmetric group on three letters.

~~~sh
python search/private_input.py
python search/private_input.py --test
~~~


