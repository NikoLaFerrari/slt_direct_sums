from gen_sign import *
import seven_disjoint as sd
rows=sd.system()
lp=prep(rows)
res=lp.solve(dual=1)
assert res.status==0,res.message
proof=exact(lp,res.x)
sd.verify(proof)
sd.WEIGHTS.write_text(json.dumps(proof,separators=(',',':'))+'\n')

