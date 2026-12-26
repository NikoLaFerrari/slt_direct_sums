from pathlib import Path
src=Path('update_tex.py')
text=src.read_text().replace('leave 851 reduced','leave 849 reduced')
key="extras+=Path('current.tex')"
text=text.replace(key,"extras+=Path('sixdisjoint.tex').read_text().rstrip()+'\\n\\n'\n"+key)
src.write_text(text)
src=Path('current.tex')
s=src.read_text().replace(r'\bottomrule',r'''Also page~\pageref{pg:sixend}&271&1,763&2,596&4,630&87&318&444&849\\
\bottomrule''')
src.write_text(s)
src=Path('update_md.py')
s=src.read_text().replace("**851**","**849**").replace("4,639 in total","4,630 in total").replace("851 reduced ones","849 reduced ones").replace("reduced851","reduced849").replace("new851","new849")
s=s.replace("\n\n- Eight positions cannot",'''
| Also exclude six disjoint doubled pairs and two constants on one side | 271 | 1,763 | 2,596 | 87 | 318 | 444 |

- Six disjoint doubled pairs with two constant positions in one factor are impossible whenever the product of the other two alphabet sizes, each decreased by one, is at most nine. At a row with five moves the cycles at different partner patterns must be linearly independent. This limits how many supports can contain such rows. The last arithmetic step combines 61 inequalities. [Proof, pp. 62–65](ds_product_witnesses.pdf#page=62) · [Python checker](search/six_disjoint.py) · [Integer weights](search/six_disjoint_certificate.json)
- Eight positions cannot''')
s=s.replace('python search/sign_counts.py','python search/sign_counts.py\npython search/six_disjoint.py')
src.write_text(s)
