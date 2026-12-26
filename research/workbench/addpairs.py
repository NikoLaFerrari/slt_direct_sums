from pathlib import Path
p=Path("project/search/private_input.py")
s=p.read_text()
if 'def pair_test(' not in s:
 s=s.replace('def expanded(n, group):',Path('pairfragment.py').read_text()+'\ndef expanded(n, group):')
 s=s.rstrip()+'\n    pair_test(args.test)\n'
p.write_text(s)
p=Path("vpri1.tex")
s=p.read_text().replace(r'--\pageref{outcome} show why a natural rule for moving slots fails on both examples, for every $q$.',r'--\pageref{two} rule out the proposed placement model on both examples for every $q$, even when different records use different ways to repair the missing moves.')
p.write_text(s)
p=Path("vpri2.tex")
s=p.read_text().replace('It leaves open a mixture of local repairs and displacements on the second table, and other rules for recording the slots.',r'The stronger result on page~\pageref{two} then removes both extra hypotheses by a different argument.')
p.write_text(s)
p=Path("vpri3.tex")
s=p.read_text()
if 'Combining witnesses' not in s:s=s.replace(r'\secpage{Verification and scope}',Path('vpri4.tex').read_text()+'\n'+r'\secpage{Verification and scope}')
s=s.replace(r'The common counting functions are in \code{search/three\_tags.py}.',r'It tests all 256 pairs of agreement patterns on page~\pageref{two} using the common counting functions in \code{search/three\_tags.py}.').replace('all 256 pairs of agreement patterns','all 256 agreement patterns')
s=s.replace(r'It also compares the marked deletion tests on the actual expanded labels against the base results on page~\pageref{outcome}.',r'It compares the marked tests against page~\pageref{outcome}. It also explicitly constructs each pair of copies on page~\pageref{two} and checks the same survivors by successive deletions in the order $Z,Y,B,A$, allowing just the move linking the pairs.')
s=s[:s.index(r'\head{What a construction')]+r'''\head{Scope.}
Theorem~\ref{stronger} rules out even a mixture of local repairs and displacements for the specified second table and placement model. One possible change is to use different base tables in different copies. The proof would then require common projected words in the copies it connects. No argument here imposes such a structure on arbitrary product witnesses.
\end{document}
'''
p.write_text(s)
p=Path("vpri_summary.tex")
s=p.read_text()
s=s[:s.index('If the assigned set')] +r'''Instead, pair copies along a required tag move at $01112$. Count an extra move at the projected word $0102$, supplied by a move at $03102$ and transfer to zero. For all 256 possible agreement patterns on the other symbols a nonempty set remains on four inputs and contains $0102$. This links the pairs and proves the same contradiction. Both arguments allow arbitrary deletions preserving the local requirements within each copy.

See \texttt{private\_input.pdf} for the construction, precise hypotheses and checks. The unrestricted problem remains open.
'''
p.write_text(s)
p=Path("vpri_summary.md")
s=p.read_text().replace('The second passes, but fails when all single-zero defects have displacements and the assignments as sets are determined by A,B,Z.', 'The second passes this test but is ruled out by combining pairs of copies. Just the moves at tag A above the two base words 01112 and 03102 force dimension four, even when some moves preserve assignments and others displace a zero.')
p.write_text(s)
