"""The formal E of Lean (StepE.lean: Ya, Yb, EE, with q in the variable x/(2c0)) must vanish on Treschev's series,
and Step.lean's h(0,0), Wronskian(0,0) must be nonzero. Degrees <= K."""
import numpy as np, math
from series import run
K=21
def mul(A,B):
    C=np.zeros((K+1,K+1),complex)
    for i in range(K+1):
        for j in range(K+1-i):
            if A[i,j]!=0: C[i:,j:]+=A[i,j]*B[:K+1-i,:K+1-j]
    I,J=np.indices(C.shape); C[I+J>K]=0; return C
def comp(c,G):
    R=np.zeros((K+1,K+1),complex)
    for a in c[::-1]: R=mul(R,G); R[0,0]+=a
    return R
der=lambda c:[(i+1)*c[i+1] for i in range(len(c)-1)]
for r in ('gold','sqrt2'):
    th=2*math.pi*{'gold':(5**.5-1)/2,'sqrt2':2**.5-1}[r]; mu=np.exp(1j*th/2); ka=1/(2*math.cos(th/2))
    q,phi=run(K,r,'0',1500)
    q=[float(x.mid()) for x in q] if isinstance(q,(list,tuple)) else q
    P=np.zeros((K+1,K+1),complex)
    for n in range(1,K+1,2):
        for k in range(n+1): P[n-k,k]=float(phi[n][k].mid())
    I,J=np.indices(P.shape); rot=lambda s,F:F*mu**(s*(I-J).astype(float))
    print(r,'len q',len(q),'first',q[:4])
    c=np.zeros(K+2)
    for n,x in enumerate(q):
        if n<K+2: c[n]=x*(1/ka)**n                  # run() returns coefficients by powers of x -> normalised variable
    c=list(c); cos=[0 if i%2 else (-1)**(i//2)/math.factorial(i) for i in range(K+1)]
    sin=[(-1)**(i//2)/math.factorial(i) if i%2 else 0 for i in range(K+1)]
    for eps in (0,1e-3):
        c2=list(c); c2[4]+=eps
        a,b=rot(-1,P),rot(1,P); m=ka/2*(a+b); d=(a-b)/2
        Q0,Q1,Q2=comp(c2,m),comp(der(c2),m),comp(der(der(c2)),m); C,S=comp(cos,d),comp(sin,d)
        Ya=ka/2*mul(Q1,C)-.5*mul(Q0,S); Yb=ka/2*mul(Q1,C)+.5*mul(Q0,S); E=rot(1,Ya)+rot(-1,Yb)
        h0=(ka**2*Q2[0,0]+Q0[0,0])/4
        scale=.2**(I+J)
        print('  q4+%g: |E| (radius .2, deg<=19) = %.2e'%(eps,abs(E*scale)[I+J<=19].sum()),' h0=%.4f'%h0.real,' w0=%.4f'%abs(h0*(mu**-4-mu**4)))
    # remaining smallness hypotheses of `Good` at small radius (l1 norms, truncated at degree K)
    h=rot(1,ka**2/4*mul(Q2,C)+.25*mul(Q0,C)); lam=mu*mu
    fz=np.zeros_like(P); fz[:-1,:]=P[1:,:]*(I[:-1,:]+1); fw=np.zeros_like(P); fw[:,:-1]=P[:,1:]*(J[:,:-1]+1)
    W=mul(h,mul(fz,rot(2,fw))/lam-lam*mul(rot(2,fz),fw))
    v=np.zeros(K+1,complex)
    for i in range(K+1):
        for j in range(K+1-i): v[i+j]+=m[i,j]
    qv=np.zeros(K+1,complex); 
    for a_ in c[:K+1][::-1]: qv=np.convolve(qv,v)[:K+1]; qv[0]+=a_
    for rho in (.005,.02):
        N=lambda F:abs(F*rho**(I+J)).sum(); D=lambda F,x:N(F-x*((I+J)==0))
        dv=sum(abs(i*v[i])*rho**(i-1) for i in range(2,K+1))
        print('  rho=%g: |phi|=%.3f<=1 |phi_z-1|=%.4f<=.5 |v\'-1|=%.4f<=.5 |h-h0|/|h0|=%.4f<=.25 |W-w0|/|w0|=%.4f<=.25 |q(v)|=%.4f'
          %(rho,N(P),D(fz,1),dv,D(h,h[0,0])/abs(h[0,0]),D(W,W[0,0])/abs(W[0,0]),sum(abs(qv)*rho**np.arange(K+1))))
