"""The equation EL of the final Lean theorem (original variables, literal transcription) on the independently computed series."""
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
der=lambda c:[(i+1)*c[i+1] for i in range(len(c)-1)]+[0]
cos=[(1j**i+(-1j)**i)/(2*math.factorial(i)) for i in range(K+1)]
sin=[(1j**i-(-1j)**i)/(2j*math.factorial(i)) for i in range(K+1)]
def EL(lam,f,P):
    rot=lambda s:P*lam**(s*(I-J).astype(float))
    a,b=.5*(rot(-1)+P),.5*(rot(-1)-P); c,d=.5*(P+rot(1)),.5*(P-rot(1))
    return .5*mul(comp(der(f),a),comp(cos,b))+.5*mul(comp(f,a),comp(sin,b))+.5*mul(comp(der(f),c),comp(cos,d))-.5*mul(comp(f,c),comp(sin,d))
R=.2
for r in ('gold','sqrt2'):
    th=2*math.pi*{'gold':(5**.5-1)/2,'sqrt2':2**.5-1}[r]; lam=np.exp(1j*th)
    q,phi=run(K,r,'0',1500); P=np.zeros((K+1,K+1),complex)
    for n in range(1,K+1,2):
        for k in range(n+1): P[n-k,k]=float(phi[n][k].mid())
    f=[float(q[i].mid()) if i<len(q) else 0. for i in range(K+1)]
    n=lambda E:(abs(E)*R**N)[N<=K-2].max()
    g=list(f); g[4]+=1e-3
    print(r,'f0,f2,f4=',f[0],f[2],f[4],' |EL|=%.1e'%n(EL(lam,f,P)),' f4 shifted by 1e-3: %.1e'%n(EL(lam,g,P)), ' f2 formula: %.1e'%abs(f[2]-(2*math.cos(th/2)**-2/4-.5)))
