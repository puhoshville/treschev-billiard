"""Defect t of the starting point (truncated Treschev series): every inequality of the structure St of the earlier proof (commit 44a48ca), as rho -> 0."""
import numpy as np, math
from series import run
K=15; I,J=np.indices((K+1,K+1)); N=I+J
def mul(A,B):
    C=np.zeros((K+1,K+1),complex)
    for i in range(K+1):
        for j in range(K+1-i):
            if A[i,j]!=0: C[i:,j:]+=A[i,j]*B[:K+1-i,:K+1-j]
    C[N>K]=0; return C
def comp(c,G):
    R=np.zeros((K+1,K+1),complex)
    for a in c[::-1]: R=mul(R,G); R[0,0]+=a
    return R
der=lambda c:[(i+1)*c[i+1] for i in range(len(c)-1)]
for r in ('gold','sqrt2'):
    th=2*math.pi*{'gold':(5**.5-1)/2,'sqrt2':2**.5-1}[r]; mu=np.exp(1j*th/2); ka=1/(2*math.cos(th/2)); lam=mu*mu
    q,phi=run(K,r,'0',1500); P=np.zeros((K+1,K+1),complex)
    for n in range(1,6,2):                       # phi truncated at degree 5, q at degree 6: E = O_7
        for k in range(n+1): P[n-k,k]=float(phi[n][k].mid())
    c=[float(q[i].mid())/ka**i if i<=6 else 0. for i in range(K+1)]
    rot=lambda s,F:F*mu**(s*(I-J).astype(float))
    a,b=rot(-1,P),rot(1,P); m=ka/2*(a+b); d=(a-b)/2
    cos=[0 if i%2 else (-1)**(i//2)/math.factorial(i) for i in range(K+1)]; sin=[(-1)**(i//2)/math.factorial(i) if i%2 else 0 for i in range(K+1)]
    Q0,Q1,Q2=comp(c,m),comp(der(c),m),comp(der(der(c)),m); C,Sn=comp(cos,d),comp(sin,d)
    E=rot(1,ka/2*mul(Q1,C)-.5*mul(Q0,Sn))+rot(-1,ka/2*mul(Q1,C)+.5*mul(Q0,Sn))
    v=np.array([sum(m[i,n-i] for i in range(n+1)) for n in range(K+1)])
    z=m.copy()
    for _ in range(K): z=m-comp([0,0]+list(v[2:]),z)
    h=rot(1,ka**2/4*mul(Q2,C)+.25*mul(Q0,C))
    fz=np.zeros_like(P); fz[:-1]=P[1:]*(I[:-1]+1); fw=fz.T.copy()
    W=mul(h,mul(fz,rot(2,fw))/lam-lam*mul(rot(2,fz),fw))
    print(r,'max |E| in degrees <=6: %.1e'%abs(E[N<=6]).max())
    for rho in (.01,.001,.0001):
        nm=lambda F,x=0:(abs(F-x*(N==0))*rho**N).sum()
        w=lambda F,k:(abs(F)*(N>=k)*rho**(N-k+1.)*(N+1.)**3).sum()
        t=dict(z=w(z,2),c=w(C,1),dv=sum(abs(i*v[i])*rho**(i-1) for i in range(2,K+1)),f=nm(P),fz=nm(fz,1),h=nm(h,h[0,0]),w=nm(W,W[0,0]))
        print('  rho=%g  t=%.2e (limited by %s)  |E|=%.1e  |E|/rho^3=%.1e'%(rho,max(t.values()),max(t,key=t.get),nm(E),nm(E)/rho**3))
