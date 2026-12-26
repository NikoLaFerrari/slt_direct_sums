from pathlib import Path
p=Path('update_tex.py')
f=p.read_text().replace('With exactly three nonbinary inputs in one marginal, all five remaining inputs in that marginal must be binary. Under the four-symbol cap, 1,276 reduced profiles remain, including 154 with two ternary inputs.', 'Under this cap each marginal needs at least four nonbinary inputs. There are 1,271 reduced profiles left, including 154 with two ternary inputs.')
f=f.replace('src=src.replace(marker,extras+marker)',r"""extras+=Path('qt.tex').read_text().rstrip()+'\n\n'
src=src.replace(marker,extras+marker)""")
p.write_text(f)
p=Path('new_pages.tex')
f=p.read_text().replace('603&1,276'+r'\\','603&1,276'+r'''\\
Also page~\pageref{pg:QT}&448&3,119&4,340&7,907&154&519&598&1,271\\''')
p.write_text(f)
p=Path('update_md.py')
f=p.read_text().replace('**154 reduced profiles**','Both factors require at least four nonbinary inputs. **154 reduced profiles**').replace('1,276','1,271').replace('1276','1271').replace('7,937','7,907')
f=f.replace('154 | 519 | 603 |','''154 | 519 | 603 |
| Also exclude the last shapes with three nonbinary inputs | 448 | 3,119 | 4,340 | 154 | 519 | 598 |''')
f=f.replace('- The five remaining shapes with a pure ternary',r'''- The remaining three-tag case has two injective quaternary tags and one ternary tag. At two different values of a tag, the other tag pairs shattering a given pair of bits overlap at most once. This restricts the two values together. The 154 refutations use this comparison and the same five-bit enumeration. [Proof, p. 34](ds_product_witnesses.pdf#page=34) · [Manifest](search/five_bit_quaternary_proofs.json) · [Proofs](search/five_bit_quaternary_proofs.tar.xz)
- The five remaining shapes with a pure ternary''')
cmd='python search/five_bit_search.py /tmp/slt-planes.txt /path/to/drat-trim'
f=f.replace(cmd,cmd+'\n'+cmd+' --two-quaternary')
p.write_text(f)
