from pathlib import Path
src=Path('update_tex.py')
s=src.read_text();i=s.index('For two classes of DS');j=s.index(r'\par',i)
s=s[:i]+r'''For two classes of DS dimension three, Wang puts the maximum product dimension at seven or eight. We prove that eight positions require at least five joint labels at one input, at least four nonbinary positions in each factor and at least 2,240 joint rows. Pages~\pageref{pg:private}--\pageref{pg:cap4} finish the alphabet reduction. The companion note \texttt{four\_label\_bound.pdf} gives a shorter proof. The unrestricted maximum remains open.
'''+s[j:]
key="extras+=Path('current.tex').read_text().rstrip()+'\\n\\n'"
s=s.replace(key,key+"\nextras+=Path('closefour.tex').read_text().rstrip()+'\\n\\n'")
src.write_text(s)
src=Path('current.tex')
s=src.read_text().replace('Remaining cases with four joint labels or fewer','Eliminating all cases with at most four joint labels')
s=s.replace('The counts below continue','The intermediate counts below continue')
s=s.replace(r'\bottomrule',r'''Also page~\pageref{pg:grid4} and the next&0&0&3&3&0&0&1&1\\
Final check on page~\pageref{pg:cap4}&0&0&0&0&0&0&0&0\\
\bottomrule''')
s=s.replace('Also page~\\pageref{pg:grid4} and the next','Two constants excluded')
s=s.replace('Structure of the 17 cases.', 'Structure of the last 17 cases.')
s=s.replace('It reproduces both sets of counts and exports the last reduced list.', 'It reproduces both sets of counts. The final reduced list is empty.')
s=s[:s.index(r'\textbf{Scope.}')]+r'''\textbf{Scope.}
The table settles the four-label case. It does not cover inputs with larger joint alphabets. The unrestricted maximum remains either seven or eight.
'''
src.write_text(s)
src=Path('closefour.tex')
s=src.read_text().replace('pairs of possible partitions into overlapping unions','choices of the row and column unions')
src.write_text(s)
src=Path('update_md.py')
s=src.read_text();i=s.index("An eight-input witness requires");j=s.index("'''+src[j:]",i)
s=s[:i]+'''An eight-input witness requires **five or more joint labels at some input**, **at least four nonbinary positions in each factor** and **at least 2,240 rows**. No four-label profile survives. The unrestricted seven-versus-eight question remains open. '''+s[j:]
key='## Latest reductions'
s=s.replace(key,'''## The four-label theorem

The [13-page proof](four_label_bound.pdf) and [LaTeX source](four_label_bound.tex) give a short route that uses no solver or proof archives. The [full research note](ds_product_witnesses.pdf#page=66) also gives the volume bound. Each of the five or more joint labels at one input leaves a seven-position witness of at least 448 rows by the separate [volume argument](ds_product_witnesses.pdf#page=25).

Run the following checks from this directory. They use Python 3.10 or later with the standard library and a C++20 compiler.

\`\`\`sh
python search/four_label_bound.py
c++ -O3 -std=c++20 search/star_unions.cpp -o /tmp/ds-unions
/tmp/ds-unions
\`\`\`

The [Python program](search/four_label_bound.py) verifies two binary cube facts and [eleven positive integer combinations](search/four_label_weights.json) using 910 inequalities. The [graph program](search/star_unions.cpp) handles two stars at a critical row. It checks 484 final arrays with zero survivors. [A second implementation](search/two_stars.cpp) starts with the four individual graphs and reaches the same conclusion.

The earlier search archives are retained to reproduce the intermediate results. Their checks are independent of this short route. The [profile enumeration](search/normalize_profiles.py) records where each case was removed.

## Latest reductions''')
i=s.index('The original profiles count 83');j=s.index('\n',i)
s=s[:i]+'The [last 17 profiles](search/reduced17.json) are an intermediate list. Sixteen have two constants in one marginal. The last has a square, five disjoint positions and two pure quaternary positions on opposite sides.'+s[j:]
s=s.replace(' | 12 | 32 | 39 | 4 | 7 | 6 |',''' | 12 | 32 | 39 | 4 | 7 | 6 |
| Also exclude two constants in one marginal | 0 | 0 | 3 | 0 | 0 | 1 |
| Final paired count | 0 | 0 | 0 | 0 | 0 | 0 |''')
s=s.replace('python search/normalize_profiles.py --export new17.json\ncmp new17.json search/reduced17.json','python search/normalize_profiles.py')
s=s.replace('The smallest remaining regime has one pure ternary input in each factor. Cases with five or more joint labels at an input are outside the profile enumeration. The volume theorem still applies to them.', 'The four-label theorem covers this entire batch. Any construction must now use a larger joint alphabet somewhere.')
src.write_text(s)
src=Path('project/eight_point_reduction.md')
s=src.read_text()
i=s.index('The [new volume');j=s.index('\n',i)
s=s[:i]+'''The [four-label theorem](four_label_bound.pdf) now forces at least five joint symbols at some input. Together with the [volume theorem](ds_product_witnesses.pdf#page=25) it gives **2,240 rows** without an alphabet cap. The [search record](laptop_search.md) and [consolidated note](ds_product_witnesses.pdf) give the current proof. The intermediate counts below remain available for reproduction.'''+s[j:]
src.write_text(s)
src=Path('project/search/normalize_profiles.py')
s=src.read_text();key='    raw, reduced = verify(True, True, True, True, True, True, disjoint=True,\n                          one_square=True, mixed_three=True, signs=True, six=True,\n                          private=True, two_stars=True, final=True)'
s=s.replace(key,'    assert count_by_size(raw) == {8: 3} and count_by_size(reduced) == {8: 1}\n'+key)
src.write_text(s)
