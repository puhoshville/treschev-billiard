"""Formal Treschev series in ball arithmetic (python-flint).
phi=sum phi_jk z^j w^k, q=sum q_n t^n, q_0=1; s=j-k, C=cos(s th/2), S=sin(s th/2).
Midpoint coords: m_jk=C phi_jk, D_jk=S phi_jk,  X=q'(m)cosh(D)/2, Y=q(m)sinh(D)/2,
equation: E_jk = 2 C X_jk - 2 S Y_jk = 0. Normalisation phi_{k+1,k}=0 (k>=1).
Homogeneous degree-n part is stored as a univariate polynomial in w (coeff k <-> z^{n-k}w^k).
Usage: series.py N rot(gold|sqrt2|e) q3 bits      theta=2*pi*rot"""
import sys, math
from flint import arb, arb_poly, ctx
def run(N, rot, q3=0, bits=3000):
    ctx.prec=bits
    r=rot if isinstance(rot,arb) else {'gold':(arb(5).sqrt()-1)/2,'sqrt2':arb(2).sqrt()-1,'e':arb(1).exp()-2}[rot]
    h=arb.pi()*r
    C=[(h*s).cos() for s in range(N+2)]; S=[(h*s).sin() for s in range(N+2)]
    Z=arb_poly([0]); P1=arb_poly([1])
    q=[arb(0)]*(N+3); q[0]=arb(1); q[2]=(S[1]/C[1])**2/2; q[3]=arb(q3)
    phi={1:[arb(1),arb(1)]}
    m={1:arb_poly([C[1],C[1]])}; D={1:arb_poly([S[1],-S[1]])}
    ch={0:P1,1:Z}; sh={0:Z,1:D[1]}
    pw={0:{0:P1},1:{1:m[1]}}   # pw[p][n]: degree n part of m^p
    def comb(coef,n):
        t=Z
        for p in range(0,n+1):
            c=coef(p)
            if p in pw and n in pw[p] and not (c==0): t+=pw[p][n]*c
        return t
    dq={0:Z,1:m[1]*(2*q[2])}; qq={0:P1,1:Z}
    for n in range(2,N+1):
        m[n]=D[n]=Z
        for p in range(2,n+1):
            t=Z
            for j in range(1,n-p+2):
                if n-j in pw[p-1]: t+=m[j]*pw[p-1][n-j]
            pw.setdefault(p,{})[n]=t
        cn=Z; sn=Z
        for j in range(1,n):
            cn+=D[j]*sh[n-j]*j; sn+=D[j]*ch[n-j]*j
        cn=cn*(arb(1)/n); sn=sn*(arb(1)/n)
        pw[1][n]=Z
        a=comb(lambda p:(p+1)*q[p+1],n); b=comb(lambda p:q[p],n)
        X=a+cn; X=a
        for j in range(1,n): X+=dq[j]*ch[n-j]
        Y=sn
        for j in range(1,n): Y+=qq[j]*sh[n-j]
        E=[C[abs(n-2*k)]*X[k]-(S[abs(n-2*k)]*(1 if n>=2*k else -1))*Y[k] for k in range(n+1)]
        if n%2:
            k=(n-1)//2
            bn=arb(math.comb(n,k))*C[1]**n
            q[n+1]=-E[k]/(C[1]*(n+1)*bn)
            for i in range(n+1): E[i]+=C[abs(n-2*i)]*(n+1)*q[n+1]*math.comb(n,i)*C[1]**n
        f=[]
        for k in range(n+1):
            s=abs(n-2*k)
            f.append(arb(0) if s==1 else -E[k]/(2*q[2]*C[s]**2-S[s]**2))
        phi[n]=f
        m[n]=arb_poly([f[k]*C[abs(n-2*k)] for k in range(n+1)])
        D[n]=arb_poly([f[k]*S[abs(n-2*k)]*(1 if n>=2*k else -1) for k in range(n+1)])
        pw[1][n]=m[n]; ch[n]=cn; sh[n]=sn+D[n]
        dq[n]=a+m[n]*(2*q[2])
        if n%2: dq[n]+=pw[n][n]*((n+1)*q[n+1])
        qq[n]=b
    return q,phi
if __name__=='__main__':
    N=int(sys.argv[1]); q,phi=run(N,sys.argv[2],sys.argv[3],int(sys.argv[4]))
    print('#',*sys.argv[1:]); print('q2,q4,q6',[q[i].str(12) for i in(2,4,6)])
    print(' n   log10|q_n|   |q_n|^(1/n)  log|q_n|/(n log n)  (max|phi_n|)^(1/n)  relerr')
    for n in range(4,N+2,2):
        if n%max(2,2*(N//40)) : continue
        x=q[n]; l=float(abs(x).log().mid()); f=max(float((abs(c)+arb(10)**-400).log().mid()) for c in phi[n-1])
        print('%3d %11.4f %11.5f %12.5f %14.5f   %s'%(n,l/math.log(10),math.exp(l/n),l/n/math.log(n),math.exp(f/(n-1)),(x.rad()/abs(x)).str(2,radius=False)))
