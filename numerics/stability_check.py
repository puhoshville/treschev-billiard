"""Lemma 3: |zeta'-zeta| <= 2w/|c0| for a random symmetric odd perturbation of phi, |Delta|<=w on the bidisc."""
import numpy as np, math
from series import run
rng=np.random.default_rng(1); K=21; worst=0; wc=0
for r in ('gold','sqrt2'):
    h=math.pi*{'gold':(5**.5-1)/2,'sqrt2':2**.5-1}[r]; c0=math.cos(h)
    _,phi=run(K,r,'0',1500)
    A=np.zeros((K+1,K+1))
    for n in range(1,K+1,2):
        for k in range(n+1): A[n-k,k]=float(phi[n][k].mid())
    J,Kk=np.indices(A.shape); cs=np.cos((J-Kk)*h); sn=np.sin((J-Kk)*h)
    for rho in (.05,.15,.3):
        for t in range(20):
            B=np.where((J+Kk)%2==1,rng.normal(size=A.shape)+1j*rng.normal(size=A.shape),0)*(J+Kk<=K)*(J+Kk>=7)
            B=(B+B.T)/2; B=B/np.sum(abs(B)*rho**(J+Kk)); w=1e-3*rho; B=B*w    # l1 norm = w >= sup
            a,b=rng.uniform(0,2*np.pi,(2,400)); s=rng.uniform(.2,1,(2,400))
            R=rho*math.exp(-.1); z=R*s[0]*np.exp(1j*a); u=R*s[1]*np.exp(1j*b)
            ev=lambda C,x,y: np.polynomial.polynomial.polyval2d(x,y,C)
            def root(P):
                m=ev(P*cs,z,u); dg=np.zeros(K+1,complex)
                for i in range(K+1):
                    for j in range(K+1-i): dg[i+j]+=(P*cs)[i,j]
                dd=np.polynomial.polynomial.polyder(dg); x=m/(2*c0)
                for _ in range(60): x=x-(np.polynomial.polynomial.polyval(x,dg)-m)/np.polynomial.polynomial.polyval(x,dd)
                assert abs(np.polynomial.polynomial.polyval(x,dg)-m).max()<1e-12
                return x
            worst=max(worst,abs(root(A+B)-root(A)).max()/(2*w/abs(c0)))
            wc=max(wc,abs(np.cosh(ev((A+B)*sn,z,u))-np.cosh(ev(A*sn,z,u))).max()/(2*w))
print('max |dzeta|/(2w/|c0|) = %.3f,  max |d cos d|/(2w) = %.3f   (both must be <= 1)'%(worst,wc))
