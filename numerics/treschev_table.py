"""The planar table against the numbers published by Treschev (arXiv:1612.00187, Introduction).
For n=2 he lists a_{jk}/sqrt(binom) with f(0)=-1/2; the ends of each line, a_{0k} and a_{k0}, belong to the
planar problem with alpha_1/2pi=(3,3,1,1,...) and alpha_2/2pi=(2,5,2,2,...). His multiplier is exp(i alpha)=-exp(i theta).
Usage: treschev_table.py"""
from flint import arb, ctx
import series
ctx.prec=600
def cf(pre,per):
    x=(per+(arb(per)**2+4).sqrt())/2
    for a in reversed(pre): x=a+1/x
    return 1/x
PUB={'(3,3,1,1,...)':(cf([3,3],1),'.50276 .38788 .36853 .39228 .44643 .53202'),
     '(2,5,2,2,...)':(cf([2,5],2),'1.8853 3.6123 8.6479 23.183 66.587 200.34')}
N=14
def mul(a,b): return [sum((a[i]*b[k-i] for i in range(k+1)),arb(0)) for k in range(N+1)]
def graph(f):
    """a_0,a_2,...: height -f(x)/f(0) as a series in x, the unit being -2f(0)=1, from the support function f(psi)"""
    fac=[arb(1)]
    for k in range(1,N+2): fac.append(fac[-1]*k)
    sn=[(-1)**(k//2)/fac[k] if k%2 else arb(0) for k in range(N+1)]; cs=[arb(0) if k%2 else (-1)**(k//2)/fac[k] for k in range(N+1)]
    d=[(k+1)*f[k+1] for k in range(N+1)]; f=f[:N+1]
    x=[(p+q)/2 for p,q in zip(mul(f,sn),mul(d,cs))]; y=[p-q for p,q in zip(mul(f,cs),mul(d,sn))]
    a=[]; pw=[arb(1)]+[arb(0)]*N; lead=arb(1)
    for k in range(N+1):
        c=y[k]/lead; a.append(-c); y=[u-c*v for u,v in zip(y,pw)]; pw=mul(pw,x); lead*=x[1]
    return a
for name,(r,pub) in PUB.items():
    q,_=series.run(N+1,r+arb(1)/2,0,600); a=graph(q)
    print('alpha/2pi =',name)
    for k,p in zip(range(4,N+1,2),pub.split()): print('  a_%-2d computed %s   published %s'%(k,a[k].str(9,radius=False),p))
