"""Averaging operator (A g)(zw)=avg_{zw=c} g(zeta) cos d, zeta=v^{-1}(m), v(r)=odd part of m(r,r).
Columns g=zeta^{2n}, divided by the diagonal binom(2n,n)/4^n; weighted l1 norm of (D^-1 A - I)."""
import sys, numpy as np, math
from series import run
q3=float(sys.argv[1]); rot=sys.argv[2]; N=50
q,phi=run(N,rot,str(q3),1500)
r={'gold':(5**.5-1)/2,'sqrt2':2**.5-1}[rot]; h=math.pi*r
F={n:np.array([float(x.mid()) for x in phi[n]]) for n in phi}
def ev(z,w,fn):
    t=0
    for n in F:
        for k,c in enumerate(F[n]):
            if c: t=t+c*fn((n-2*k)*h)*z**(n-k)*w**k
    return t
vc={n:sum(F[n][k]*math.cos((n-2*k)*h) for k in range(n+1)) for n in F if n%2}
# residual of the functional equation, evaluated directly (independent of the recursion)
Q=[float(x.mid()) for x in q[:N+2]]
def S1(a,b,s):  # s=-1: d1 S(a,b), s=+1: d2 S(a,b)
    m=(a+b)/2; d=(a-b)/2; p=sum(c*m**i for i,c in enumerate(Q)); dp=sum(i*c*m**(i-1) for i,c in enumerate(Q) if i)
    return .5*(dp*np.cos(d)+s*p*np.sin(d))
L=np.exp(2j*h); f=lambda z,w: ev(z,w,lambda x:1.0)
for rr in (.05,.1,.2,.3):
    z=rr*np.exp(1j*np.linspace(0,6,40)); w=z.conj()
    a,b,c=f(z/L,w*L),f(z,w),f(z*L,w/L)
    print('residual r=%.2f: %.1e'%(rr,abs(S1(a,b,1)+S1(b,c,-1)).max()))
M=256; a,b=np.meshgrid(2*np.pi*np.arange(M)/M,2*np.pi*np.arange(M)/M,indexing='ij')
for rho in (.05,.1,.2,.3,.4):
    z=rho*np.exp(1j*(a+b)); w=rho*np.exp(1j*(a-b))
    m=ev(z,w,math.cos); D=ev(z,w,math.sin)
    ze=m/vc[1]
    for _ in range(40): ze=ze-(sum(c*ze**n for n,c in vc.items())-m)/sum(n*c*ze**(n-1) for n,c in vc.items())
    x=(m/vc[1] if len(sys.argv)>3 else ze)/rho; out=[]   # 3rd arg: plain basis t^{2n} (Wang-Zhang)
    for n in (1,2,5,10,20,40,80,160,320):
        col=(x**(2*n)*np.cosh(D)).mean(axis=1)     # function of e^{ia}; c=rho^2 e^{2ia}
        co=np.fft.fft(col)/M; dg=lambda j: math.exp(math.lgamma(2*j+1)-2*math.lgamma(j+1)-2*j*math.log(2))
        s=0
        for k in range(-min(n,40),41):
            e=co[(2*(n+k))%M]/dg(n+k)-(k==0); s+=abs(e)
        out.append(s)
    print('rho=%.2f max|zeta|/rho-1=%.1e  ||col_n||:'%(rho,abs(x).max()-1),' '.join('%.3g'%s for s in out))
