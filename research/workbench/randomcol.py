from pathlib import Path
src=Path('excolor.py').read_text().replace("le(J(4),sumz(2)+sum(4*B(z)","le(3*J(4),3*sumz(2)+sum(8*B(z)").replace("le(C(4)-o['D'](4),sumz(3)+sum((4-z)*B(z)","le(3*(C(4)-o['D'](4)),3*sumz(3)+sum(2*(4-z)*B(z)")
Path('excolor2.py').write_text(src)
src=Path('exlab7.py').read_text().replace("from excolor","from excolor2").replace('put(cg(zz,2)+4*bgt,eL*(z==zz))','put(3*cg(zz,2)+8*bgt,3*eL*(z==zz))').replace('put(cg(zz,3)+(4-zz)*bgt,Q*(z==zz))','put(3*cg(zz,3)+2*(4-zz)*bgt,3*Q*(z==zz))').replace('put(cg(zz,2)+4*bgt-sumg(zz,2),-ip*(z==zz))','put(3*cg(zz,2)+8*bgt-3*sumg(zz,2),-3*ip*(z==zz))').replace("put(4*sumg(zz,1)-2*sumg(zz,2)+4*bgt,(4*n-2*ip+UU+2*loss)","put(12*sumg(zz,1)-6*sumg(zz,2)+4*bgt,3*(4*n-2*ip+UU+2*loss)").replace("put(r['UU'](3)+4*sum(r['col']['B'](zz) for zz in range(5)),UU+loss)","put(3*r['UU'](3)+8*sum(r['col']['B'](zz) for zz in range(5)),3*(UU+loss))").replace("put(r['U'](3)+4*sum(r['col']['B'](zz) for zz in range(5)),U+UU+loss)","put(3*r['U'](3)+8*sum(r['col']['B'](zz) for zz in range(5)),3*(U+UU+loss))")
Path('exlab8.py').write_text(src)

