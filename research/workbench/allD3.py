from allD_bounds import upper
T=upper()
for m in range(1,57):
 B=[b for b in range(113) if 14*m<=T[b]-53-b and 70+2*b<=min(252+2*m,56+15*m)]
 if B:
    def loss(b):
        return 3*(36*m-258-2*T[b]+6*b)-5*((49*m+m*m)//14)
    print(m,min(B),max(B),T[max(B)],min(loss(b)for b in B))
