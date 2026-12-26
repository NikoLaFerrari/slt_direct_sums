from pathlib import Path
src=Path('baseline/ds_product_witnesses.tex').read_text()
i=src.index('Hanneke, Moran')
j=src.index(r'\hfill',i)
src=src[:i]+r'''Wang bounds the largest possible product dimension for two classes of DS dimension three between seven and eight. We prove that eight inputs require at least four nonbinary positions in each factor, with no alphabet cap (page~\pageref{pg:charge}). They require at least 1,792 rows, or 2,240 if any input uses five or more joint labels. With at most four joint labels per input, at least six inputs must use four labels and two ternary inputs must belong to opposite factors. Under that cap, four nonbinary positions in either factor force four binary positions there too. The counts on page~\pageref{pg:current} leave 925 reduced profiles, including 102 with two ternary inputs. We also exclude a family of sparse constructions with two arbitrary tag alphabets. Whether eight can be attained remains open.
\par
'''+src[j:]
src=src.replace('|B(W)|-1','|B(W)|-2').replace('at least $d-s+1$ positions','at least $d-s+2$ positions')
i=src.index('For $d=8$ and $s=6$,')
j=src.index(r'\textbf{Relation',i)
src=src[:i]+r'''For $d=8$ and $s=6$, this gives 1,024 rows. Page~\pageref{pg:rows} gives an elementary improvement to 1,280, and pages~\pageref{pg:vol}--\pageref{pg:volcheck} give 1,792. Fixing any joint label at any input leaves a seven-position witness in which at least three positions still belong to $B$.

'''+src[j:]
i=src.index(r'\section*{Proof of the theorem}')
j=src.index(r'\newpage',i)
src=src[:i]+Path('proof2.tex').read_text()+'\n'+src[j:]
src=src.replace('Page~1 gives two inputs with at least four labels.', 'Choose two inputs with at least four labels using page~1.')
src=src.replace("The current smallest surviving batch","The earlier smallest surviving batch")
marker='\\newpage\n\\section*{Finite checks and the five-position example}'
extras=Path('new_pages.tex').read_text().rstrip()+'\n\n'+Path('volume.tex').read_text().rstrip()+'\n\n'
extras+=Path('moretags.tex').read_text().rstrip()+'\n\n'
extras+=Path('fourbits.tex').read_text().rstrip()+'\n\n'
extras+=Path('fivebits.tex').read_text().rstrip()+'\n\n'
extras+=Path('qt.tex').read_text().rstrip()+'\n\n'
extras+=Path('aa.tex').read_text().rstrip()+'\n\n'
extras+=Path('charge.tex').read_text().rstrip()+'\n\n'
extras+=Path('mixed.tex').read_text().rstrip()+'\n\n'
extras+=Path('disjoint.tex').read_text().rstrip()+'\n\n'
extras+=Path('onebb.tex').read_text().rstrip()+'\n\n'
extras+=Path('mixedthree.tex').read_text().rstrip()+'\n\n'
extras+=Path('current.tex').read_text().rstrip()+'\n\n'
src=src.replace(marker,extras+marker)
src=src.replace('Every edge carries some positive triple,','Every edge carries some positive triple,')
src=src.replace("It uses ternarity only on the ordinary triple under consideration.", "Page~\\pageref{pg:unrestrictedtag} gives two additional restrictions for arbitrary ordinary alphabets.")
src=src.replace('to export the six-quaternary batch.', 'to export the intermediate six-quaternary batch. The updated count is on page~\\pageref{pg:small}.')
src=src.replace('It applies when the three alphabet sizes are arbitrary.', 'It applies at arbitrary alphabet sizes.')
src=src.replace('Choose six ordinary inputs and choose one reference label per ordinary input in each marginal.', 'Choose six ordinary inputs and one occurring reference label per ordinary input in each marginal.')
src=src.replace('References can be taken from the respective alphabets. If a proposed reference is absent, changing it to any occurring label cannot increase the number of differences.', 'For a proposed construction using an absent reference, changing it to any occurring label cannot increase the number of differences. The conclusion about two distinct inputs therefore still applies.')
Path('project/ds_product_witnesses.tex').write_text(src)
