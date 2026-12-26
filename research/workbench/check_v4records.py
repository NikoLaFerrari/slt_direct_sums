from v4apply import *
exec(open('v4apply.py').read().replace("v4x.log","v4all.log").split("def mapped")[0])
tt=tables()
lines=iter(open("v4clean.dat"))
a=0
for i,(w,T,_)in enumerate(data('tpass.dat')):
    assert 'T '+' '.join(''.join(map(str,row))for row in T)+'\n'==next(lines)
    for tab in tt[i]:
        assert 'A '+' '.join(z for x in tab for z in x)+'\n'==next(lines)
        a+=1
assert next(lines)=='END %d %d\n'%(i+1,a)
assert not list(lines)
print(i+1,a)
