from pathlib import Path
src=Path('update_tex.py')
text=src.read_text().replace('The counts on page~\\pageref{pg:current} leave 849 reduced profiles, including 87 with two ternary inputs.',r'A new restriction at arbitrary dimensions shows that two private labels of a ternary marginal must have the same partner at the extremal length (page~\pageref{pg:private}). This leaves 17 reduced profiles, including four with two ternary inputs (page~\pageref{pg:current}).')
key="extras+=Path('current.tex')"
text=text.replace(key,"extras+=Path('private.tex').read_text().rstrip()+'\\n\\n'\n"+key)
src.write_text(text)
src=Path('current.tex')
s=src.read_text().replace(r'\bottomrule',r'''Also page~\pageref{pg:privateend}&12&32&39&83&4&7&6&17\\
\bottomrule''')
s=s.replace(r'\textbf{Reproduction.}',r'''\textbf{Structure of the 17 cases.}
Each has three, four or five disjoint positions, at most one square and two to four injective positions after erasure. In sixteen cases one factor is constant at two positions. The last case has five disjoint positions, a square and one injective four-label position on each side.

\textbf{Reproduction.}''')
src.write_text(s)
src=Path('update_md.py')
s=src.read_text().replace("**87 reduced profiles**","**Four reduced profiles**").replace("**849**","**17**").replace("4,630 in total","83 in total").replace("849 reduced ones","17 reduced ones").replace("reduced849","reduced17").replace("new849","new17")
s=s.replace("\n\n- Six disjoint doubled pairs with",'''
| Also require two private levels of a ternary marginal to have the same partner | 12 | 32 | 39 | 4 | 7 | 6 |

- In a witness on \\\\(2a+b-1\\\\) positions at marginal dimensions at most \\\\(a,b\\\\), with \\\\(a\\\\ge 2\\\\), two private levels of a ternary first marginal must have the same partner label. The proof compares the deletion losses of two slices with the number of residual rows missing at the third level. This rules out 832 of 849 reduced four-label profiles, including every position with intersecting doubled pairs or a binary and a ternary marginal. [Proof, pp. 66–67](ds_product_witnesses.pdf#page=66)
- Six disjoint doubled pairs with''')
s=s.replace('and separate refutations handle the remaining 23.', 'and separate refutations handle the remaining 23. A second archive covers the 18 ternary grids even without mandatory moves on either grid axis.')
s=s.replace(' · [Proof verifier](search/mixed_three.py)',' · [Proof verifier](search/mixed_three.py) · [Relaxed formulas](search/mixed_three_relaxed_proofs.json) · [Relaxed proofs](search/mixed_three_relaxed_proofs.tar.xz)')
s=s.replace('python search/mixed_three.py /tmp/slt-mixed-three.txt /path/to/drat-trim\n','python search/mixed_three.py /tmp/slt-mixed-three.txt /path/to/drat-trim\npython search/mixed_three.py /tmp/slt-mixed-three.txt /path/to/drat-trim --relaxed\n')
src.write_text(s)
src=Path('mixedthree.tex')
s=src.read_text()
s=s.replace('All four nonbinary positions have type $T$.','One has type $T$, two others are ternary with no prescribed moves, and the fourth has arbitrary alphabet size.')
s=s.replace('One nonbinary position uses at least four labels, with no upper bound or move requirement. The other three have types $TTT$ or $TTQ$.','One uses at least four labels with no upper bound or prescribed move. The other three have types $TTQ$.')
s=s.replace('In the second case of the theorem take $D$ to be the unrestricted tag. The remaining two tags index a grid, of type $TT$ or $TQ$.','If one tag has unrestricted size, take it as $D$. The other two index a grid, either two unrestricted ternary axes ($AA$) or types $TQ$.')
s=s.replace('  TT: &','  AA: &').replace('For four $T$ positions','When all four positions are ternary')
s=s.replace('For the $TT$ grid the direct search may drop the mandatory moves on both grid positions.',r'For $AA$ the grid positions have no mandatory moves. The checker retains the older flag \texttt{TTT} for this list.')
s=s.replace(r'and, for $TT$, transposition. The 18 ternary and five other formulas are unsatisfiable. Their refutations are checked by \texttt{search/mixed\_three.py} against regenerated formulas.',r'and, for $AA$, transposition. All 18 unrestricted ternary grids and five $TQ$ grids are unsatisfiable. \texttt{search/mixed\_three.py} checks the five $TQ$ proofs and the earlier 18 proofs with extra mandatory moves. Run it again with \texttt{--relaxed} for the required 18 unrestricted ternary proofs.')
src.write_text(s)
src=Path('project/search/mixed_three.py')
s=src.read_text().replace('for each one and check its archived refutation with drat-trim.', 'for each one and check its archived refutation with drat-trim. With\n--relaxed, check the 18 ternary grids without mandatory row or column moves.')
src.write_text(s)
