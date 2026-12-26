from pathlib import Path
src=Path('project/four_label_bound.tex')
s=src.read_text()
s=s.replace('The four-label case','A necessary joint alphabet')
s=s.replace('All checks use the Python standard library or a C++20 compiler.', 'All required checks use only the Python standard library.')
i=s.index('If both marginal traces');j=s.index(r'\end{theorem}',i)
s=s[:i]+r'''If both marginal traces have DS dimension at most three, then there is a position $i$ where the set of joint labels
\[
                        E_i=\{(f_i,g_i):(f,g)\in W\}
\]
has size at least five and neither projection of $E_i$ is injective.
'''+s[j:]
s=s.replace('It does not bound the ambient factor alphabets. The unrestricted maximum remains open.', 'It allows arbitrarily many symbols where one projection is injective. For instance, large labels used to index layers on a single side cannot by themselves meet the conclusion. The unrestricted maximum remains open.')
s=s.replace('Assume both dimensions are at most three and all eight joint alphabets have size at most four. The proof proceeds by contradiction.', 'Assume both dimensions are at most three. For a contradiction, suppose every position with two noninjective projections uses at most four joint symbols.')
s=s.replace('$\\text{joint labels}$','joint labels')
s=s.replace('Three joint symbols now give a constant and an injective ternary projection. At four symbols,', 'Three joint symbols now give a constant and an injective ternary projection. At four symbols,')
s=s.replace('q=3\\text{ or }4','q\\ge3')
s=s.replace('The two supports,','The sizes $q$ at different positions may differ. The two supports,')
i=s.index(r'\secpage{A four-graph check}');j=s.index(r'\secpage{Three bits',i)
Path('finitegrid.tex').write_text(s[i:j])
s=s[:i]+Path('gridproof.tex').read_text()+'\n\n'+s[j:]
s=s.replace(r'To each tag pair $e$ assign',r'The cycle space of a graph consists of the edge arrays even at each vertex over $\F$. Its dimension is edges minus incident vertices plus nontrivial components, by a spanning forest. To each tag pair $e$ assign')
s=s.replace('Each pure position uses at most four labels.', 'We impose no upper bound on the number of pure labels.')
s=s.replace('Multiplying a count by any positive index gives','For each of the first three indices, multiplying a count by a positive index gives')
s=s.replace(r'b-j+1,\quad t-A-d+1,\quad t-A-d+1,\quad 3 .',r'b-j+1,\quad t-A-d+1,\quad t-A-d+1.')
s=s.replace('The divisor bounds for $d,f$ use factors $k-d+1,3$.', 'The divisor bound for $d$ uses the factor $k-d+1$. We impose no divisor bound for $f$ in either basis.')
s=s.replace(r'Z_{kmdf}\le K_m\binom kd 3^f .',r'Z_{kmd0}\le K_m\binom kd .')
s=s.replace('910 of 2,206','925 of 2,087')
s=s.replace('with Python 3.10 or later and a C++20 compiler.', 'with Python 3.10 or later.')
s=s.replace('c++ -O3 -std=c++20 search/star_unions.cpp -o /tmp/ds-unions\n/tmp/ds-unions\n','')
s=s.replace('The optional second implementation \\code{search/two\\_stars.cpp} enumerates the individual graphs first. It uses the cycle dimension bound explained on the next page.', r'''The two optional C++20 programs on the next page test the four-graph lemma for tag sets of size at most four. The proof in Section~\ref{graphs} applies without a size restriction and is independent of these programs.''')
i=s.index(r'\head{Second four-graph enumeration.}');j=s.index(r'\head{Certificate table.}',i)
s=s[:i]+r'''\head{Optional finite checks of Lemma~\ref{gridlemma}.}
For tag sets of size at most four, pad with isolated vertices to size four. Check the three-position projections by repeatedly deleting a row without a move. A nonempty remainder witnesses three positions. Any witness survives the deletions.

The file \code{search/star\_unions.cpp} enumerates the 67 possible total unions up to independent permutations of the tags. For each, it considers the possible row and column unions, checking the third layers forced by the symmetric differences. The 104 surviving choices have 484 possible arrays. All have a three-position witness.

The file \code{search/two\_stars.cpp} instead enumerates the four graphs. Their cycle spaces must be in direct sum in the cycle space of the complete $4\times4$ graph if the trace has dimension at most two. A dependence would lift to a nonzero array annihilating functions of at most two positions, by evenness on the tags and cancellation on the pair of tags. Therefore the four dimensions would sum to at most nine. Put a graph of minimum cycle dimension at the upper left. Its dimension is at most two, giving 14 choices up to permutations. The program finds 152 completed arrays passing the tests with both tags and one sign position. Each fails with both sign positions and one tag.

'''+s[j:]
s=s.replace('166&73&39,707,604,000','139&73&82,841,220,000').replace('244&102&8,611,920','201&103&58,897,200').replace('289&92&10,636,710,336','240&106&19,734,960')
src.write_text(s)
src=Path('closefour.tex')
s=src.read_text().replace('some input uses at least five joint labels.', 'some input uses at least five joint labels and neither marginal projection there is injective.').replace('The shorter companion note','The companion note')
s=s.replace('Here we complete the argument from the 17 profiles on the preceding page.',r'It allows arbitrarily large alphabets at injective positions. Here we complete the four-label argument from the 17 profiles on the preceding page.')
i=s.index('The lower right cell');j=s.index(r'\newpage',i)
s=s[:i]+r'''The lower right cell imposes no condition. For arbitrary tag sets this array has dimension at least three, by Lemma~4 of the companion note. Its proof uses the independence of even $2\times2$ incidence patterns of individual tag pairs. The two copies then give dimension four. The optional checks \texttt{star\_unions.cpp} and \texttt{two\_stars.cpp} verify the same conclusion for tag sets of size at most four by separate enumerations.

'''+s[j:]
s=s.replace('Its 102 positive weights yield $8{,}611{,}920$', 'Its 103 positive weights yield $58{,}897{,}200$')
src.write_text(s)
src=Path('update_tex.py')
s=src.read_text().replace('at least five joint labels at one input,','at least five joint labels at an input with two noninjective projections,')
src.write_text(s)
src=Path('update_md.py')
s=src.read_text().replace('five or more joint labels at some input','five or more joint labels at an input with two noninjective projections').replace('They use Python 3.10 or later with the standard library and a C++20 compiler.', 'Only the first is required. It uses Python 3.10 or later with the standard library. The second is an optional C++20 cross-check.').replace('using 910 inequalities','using 925 inequalities')
s=s.replace('The [graph program](search/star_unions.cpp) handles two stars at a critical row.', 'The [four-graph lemma](four_label_bound.pdf#page=5) proves the restriction on two active stars at arbitrary tag sizes. The [graph program](search/star_unions.cpp) tests it on tag sets of at most four vertices.')
src.write_text(s)
