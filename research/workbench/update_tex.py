from pathlib import Path
src=Path('baseline/ds_product_witnesses.tex').read_text()
i=src.index('Hanneke, Moran')
j=src.index(r'\hfill',i)
src=src[:i]+r'''The maximum product dimension for two classes of ordinary DS dimension three is \textbf{eight}. Pages~\pageref{pg:sharp}--\pageref{pg:lean} cover the construction and its checks. The separate proof in \texttt{sharp\_ds\_products.pdf} attains Wang's upper bound for all positive finite dimensions. This volume studies the size and shape of witnesses. Eight positions require at least five joint labels at an input with two noninjective projections, at least four nonbinary positions in each factor and at least 2,560 joint rows (page~\pageref{pg:factorfour}). Pages~\pageref{pg:private}--\pageref{pg:cap4} finish the alphabet reduction. The companion note \texttt{four\_label\_bound.pdf} gives a shorter proof. Page~\pageref{pg:seven} excludes seven disjoint positions with no bound at the eighth. Pages~\pageref{pg:orbits} and~\pageref{pg:determinant} restrict symmetries.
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
extras+=Path('signs.tex').read_text().rstrip()+'\n\n'
extras+=Path('sixdisjoint.tex').read_text().rstrip()+'\n\n'
extras+=Path('private.tex').read_text().rstrip()+'\n\n'
extras+=Path('current.tex').read_text().rstrip()+'\n\n'
extras+=Path('closefour.tex').read_text().rstrip()+'\n\n'
extras+=Path('seven_summary.tex').read_text().rstrip()+'\n\n'
extras+=Path('vol_summary.tex').read_text().rstrip()+'\n\n'
extras+=Path('tag_summary.tex').read_text().rstrip()+'\n\n'
extras+=Path('forced_extra.tex').read_text().rstrip()+'\n\n'
extras+=Path('orbit_summary.tex').read_text().rstrip()+'\n\n'
extras+=Path('cycle_summary.tex').read_text().rstrip()+'\n\n'
extras+=Path('det_summary.tex').read_text().rstrip()+'\n\n'
src=src.replace('21 December 2026','23 December 2026')
extras+=Path('link_summary.tex').read_text().rstrip()+'\n\n'
extras+=Path('sw_summary.tex').read_text().rstrip()+'\n\n'
extras+=Path('diag_summary.tex').read_text().rstrip()+'\n\n'
extras+=Path('shift_summary.tex').read_text().rstrip()+'\n\n'
extras+=Path('shift3_summary.tex').read_text().rstrip()+'\n\n'
extras+=Path('lifts_summary.tex').read_text().rstrip()+'\n\n'
extras+=Path('three_summary.tex').read_text().rstrip()+'\n\n'
extras+=Path('marks_summary.tex').read_text().rstrip()+'\n\n'
extras+=Path('vpri_summary.tex').read_text().rstrip()+'\n\n'
extras+=Path('choice_summary.tex').read_text().rstrip()+'\n\n'
extras+=Path('paths_summary.tex').read_text().rstrip()+'\n\n'
extras+=Path('load_summary.tex').read_text().rstrip()+'\n\n'
extras+=Path('pnet_summary.tex').read_text().rstrip()+'\n\n'
extras+=Path('cline_summary.tex').read_text().rstrip()+'\n\n'
extras+=Path('shar_summary.tex').read_text().rstrip()+'\n\n'
extras+=Path('sharp_summary.tex').read_text().rstrip()+'\n\n'
extras+=Path('exp8_summary.tex').read_text().rstrip()+'\n\n'
extras+=Path('lean_summary.tex').read_text().rstrip()+'\n\n'
extras+=Path('many_summary.tex').read_text().rstrip()+'\n\n'
extras+=Path('powers_summary.tex').read_text().rstrip()+'\n\n'
extras+=Path('cross_summary.tex').read_text().rstrip()+'\n\n'
extras+=Path('sparse_summary.tex').read_text().rstrip()+'\n\n'
extras+=Path('caps_summary.tex').read_text().rstrip()+'\n\n'
extras+=Path('grid_summary.tex').read_text().rstrip()+'\n\n'
extras+=Path('alph_summary.tex').read_text().rstrip()+'\n\n'
extras+=Path('corner_summary.tex').read_text().rstrip()+'\n\n'
extras+=Path('profile_summary.tex').read_text().rstrip()+'\n\n'
extras+=Path('aw_summary.tex').read_text().rstrip()+'\n\n'
extras+=Path('fc_summary.tex').read_text().rstrip()+'\n\n'
extras+=Path('jw_summary.tex').read_text().rstrip()+'\n\n'
extras+=Path('win_summary.tex').read_text().rstrip()+'\n\n'
extras+=Path('gate_summary.tex').read_text().rstrip()+'\n\n'
extras+=Path('axis_summary.tex').read_text().rstrip()+'\n\n'
extras+=Path('erase_summary.tex').read_text().rstrip()+'\n\n'
extras+=Path('rect_summary.tex').read_text().rstrip()+'\n\n'
extras+=Path('quad_summary.tex').read_text().rstrip()+'\n\n'
src=src.replace(marker,extras+marker)
src=src.replace('Every edge carries some positive triple,','Every edge carries some positive triple,')
src=src.replace("It uses ternarity only on the ordinary triple under consideration.", "Page~\\pageref{pg:unrestrictedtag} gives two additional restrictions for arbitrary ordinary alphabets.")
src=src.replace('to export the six-quaternary batch.', 'to export the intermediate six-quaternary batch. The updated count is on page~\\pageref{pg:small}.')
src=src.replace('It applies when the three alphabet sizes are arbitrary.', 'It applies at arbitrary alphabet sizes.')
src=src.replace('Choose six ordinary inputs and choose one reference label per ordinary input in each marginal.', 'Choose six ordinary inputs and one occurring reference label per ordinary input in each marginal.')
src=src.replace('References can be taken from the respective alphabets. If a proposed reference is absent, changing it to any occurring label cannot increase the number of differences.', 'For a proposed construction using an absent reference, changing it to any occurring label cannot increase the number of differences. The conclusion about two distinct inputs therefore still applies.')
for old in ['The unrestricted seven-versus-eight question remains open.', 'The unrestricted maximum remains either seven or eight.', 'The unrestricted problem remains open.', 'The unrestricted maximum at dimensions three and three remains seven or eight.']:
    src=src.replace(old,r'See page~\pageref{pg:sharp} for the unrestricted maximum.')
src=src.replace('Graph size remains unrestricted for the open problem.','The construction allows arbitrarily large graphs.')
Path('project/ds_product_witnesses.tex').write_text(src)
