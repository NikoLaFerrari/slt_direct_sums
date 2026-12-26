from pathlib import Path
def take(n):return Path(n+'.tex').read_text()
s=take('sharp1')
h=s[:s.index(r'{\color{navy}\LARGE')].replace('The maximum DS dimension of a product of two classes','Powers of a single DS class').replace('The maximum DS dimension of a product','Powers of a single DS class').replace('arrows.meta,positioning','arrows.meta,positioning,calc').replace('A sharp direct-sum theorem for ordinary DS dimension','Fixed classes, anchored dimension and support of joint moves')
s2=s[s.index(r'\secpage{Definitions'):s.index(r'\head{Fixing')]
s5=take('sharp5')
refs=s5[s5.index(r'\begingroup\small'):]
refs=refs.replace('Theorems 6.1 and 6.2, Section 7 and Appendix D','Theorem 6.2, Lemma D.1 and Proposition D.3')
refs=refs.replace(r'\end{thebibliography}',r'''\bibitem{many} \emph{Sharp bounds for the DS dimension of finite products}. Companion draft,
\texttt{many\_ds\_products.pdf}, 22 December 2026.
\end{thebibliography}''')
text=''.join([h,take('pow1'),s2]+[take('pow'+str(i)) for i in [2,3,4,5,6,7,9,10,11,12,13,14,15,16,17,8]]+[refs])
Path('project/ds_powers.tex').write_text(text)
