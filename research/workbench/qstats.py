import sys
for t in range(7):
 lines=[l.split() for s in sys.argv[1:] for l in open(s) if int(l.split()[0])==t]
 if not lines:continue
 print(t,len(lines),[(b,sum(float(z[-1])<=b-1 for z in lines)) for b in range(11-6*t,14-5*t)])
