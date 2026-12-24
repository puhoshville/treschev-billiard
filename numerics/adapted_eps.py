"""Smallness hypotheses zsmall, esmall of the earlier proof (lean/Treschev/Circle.lean in commit 44a48ca) for the actual Treschev series.
zeta = v^{-1}(m/(2c)), e = cos d, truncated at degree K. Prints eps needed at radius rho (need <= 1/400)."""
import math, sys
from series import run
K=19
def mul(A,B):
    C={}
    for (a,b),x in A.items():
        for (c,d),y in B.items():
            if a+b+c+d<=K: C[a+c,b+d]=C.get((a+c,b+d),0)+x*y
    return C
def add(A,B,s=1):
    C=dict(A)
    for k,y in B.items(): C[k]=C.get(k,0)+s*y
    return C
for rot,r in (('gold',(5**.5-1)/2),('sqrt2',2**.5-1)):
    h=math.pi*r; q,phi=run(K,rot,'0',1500)
    m={};D={}
    for n in range(1,K+1,2):
        for k in range(n+1):
            f=float(phi[n][k].mid()); j=n-k
            m[j,k]=f*math.cos((j-k)*h)/(2*math.cos(h)); D[j,k]=f*math.sin((j-k)*h)   # d=-iD
    u=[sum(x for (j,k),x in m.items() if j+k==N) for N in range(K+1)]
    z={}
    for _ in range(K//2+2):
        t=dict(m); sq=mul(z,z); pw=z
        for N in range(3,K+1,2):
            pw=mul(pw,sq); t=add(t,{k:u[N]*x for k,x in pw.items()},-1)
        z=t
    D2=mul(D,D); e={(0,0):1.0}; pw={(0,0):1.0}
    for i in range(1,K//2+1):
        pw=mul(pw,D2); e=add(e,{k:x/math.factorial(2*i) for k,x in pw.items()})
    ds=[sum(x for (j,k),x in z.items() if j+k==N) for N in range(K+1)]
    print(rot,'diag sums of zeta: N=1: %.12f, max other %.1e'%(ds[1],max(abs(x) for i,x in enumerate(ds) if i!=1)))
    for rho in (.001,.003,.005,.01,.05):
        ez=sum(abs(x)*(j+k+1)**3*rho**(j+k-1) for (j,k),x in z.items() if j+k>=2)
        ee=sum(abs(x)*(j+k+1)**3*rho**(j+k) for (j,k),x in e.items() if j+k>=1)
        print('  rho=%.3f eps_zeta=%.2e eps_e=%.2e  ok=%s'%(rho,ez,ee,max(ez,ee)<=1/400))
