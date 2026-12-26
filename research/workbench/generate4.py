from gen_sign import *
import four_label_bound as four
proofs={}
for case in four.CASES:
 rows=four.system(case)
 lp=prep(rows);y=lp.solve(dual=1)
 if not y.success:print('FAILED',case,y.status,flush=True);continue
 pr=exact(lp,y.x)
 print(case,len(lp.V),*four.verify(case,pr),flush=True)
 proofs[case]=pr
if len(proofs)==len(four.CASES):
 four.WEIGHTS.write_text(json.dumps(proofs,separators=(',',':'))+'\n')
