from pathlib import Path
def take(n):return Path(n+'.tex').read_text()
s=take('sharp1')
h=s[:s.index(r'{\color{navy}\LARGE')].replace('The maximum DS dimension of a product of two classes','Product dimensions at different DS ranks').replace('The maximum DS dimension of a product','Product dimensions at different DS ranks').replace('A sharp direct-sum theorem for ordinary DS dimension','Higher-rank DS product constructions')
s5=take('sharp5')
refs=s5[s5.index(r'\begingroup\small'):]
refs=refs.replace(r'\begingroup\small',r'\begingroup\small\raggedright')
refs=refs.replace('Theorems 6.1 and 6.2, Section 7 and Appendix D','Theorem 7.2 and Appendix D')
refs=refs.replace(r'\end{thebibliography}',r'''\bibitem{ordinary} \emph{The maximum DS dimension of a product of two classes}. Companion draft, \texttt{sharp\_ds\_products.pdf}, 22 December 2026.
\bibitem{many} \emph{Sharp bounds for the DS dimension of finite products}. Companion draft, \texttt{many\_ds\_products.pdf}, 22 December 2026.
\end{thebibliography}''')
h=h.replace('22 December 2026','23 December 2026')
text=''.join([h]+[take('rank'+str(i)) for i in (1,2,3,4,5,6,7,9,10,11,12,13,14,15,16,8)]+[refs])
Path('project/cross_rank_ds.tex').write_text(text)
