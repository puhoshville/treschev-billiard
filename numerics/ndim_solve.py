import numpy as np, itertools, sys
from math import comb,sqrt,pi
D=int(sys.argv[1]) if len(sys.argv)>1 else 9
def basis(nv,D):
    B=[e for e in itertools.product(range(D+1),repeat=nv) if sum(e)<=D]; return sorted(B,key=lambda e:(sum(e),e))
class Alg:
    def __init__(s,nv,D):
        s.B=basis(nv,D); s.ix={e:i for i,e in enumerate(s.B)}; s.n=len(s.B); s.E=np.array(s.B); s.deg=s.E.sum(1)
        cnt=[int((s.deg<=D-d).sum()) for d in s.deg]
        I=[];J=[];K=[]; code=(D+1)**np.arange(nv); c=s.E@code; lut=np.full((D+1)**nv,-1); lut[c]=np.arange(s.n)
        for i in range(s.n):
            j=np.arange(cnt[i]); I.append(np.full(cnt[i],i));J.append(j);K.append(lut[c[i]+c[j]])
        s.I=np.concatenate(I);s.J=np.concatenate(J);s.K=np.concatenate(K); s.code=code;s.lut=lut;s.c=c;s.D=D
    def mul(s,a,b):
        v=a[s.I]*b[s.J]; return np.bincount(s.K,v.real,s.n)+1j*np.bincount(s.K,v.imag,s.n)
    def one(s): v=np.zeros(s.n,complex); v[0]=1; return v
    def var(s,l): v=np.zeros(s.n,complex); e=[0]*s.E.shape[1]; e[l]=1; v[s.ix[tuple(e)]]=1; return v
    def d(s,a,l):
        r=np.zeros(s.n,complex); ok=s.E[:,l]>0; r[s.lut[s.c[ok]-s.code[l]]]=a[ok]*s.E[ok,l]; return r
    def fun(s,co,x):   # sum co[k] x^k, x(0)=0
        r=co[-1]*s.one()
        for k in co[-2::-1]: r=s.mul(r,x); r[0]+=k
        return r
    def inv(s,a): return s.fun([(-1)**k for k in range(s.D+1)],a/a[0]-s.one())/a[0]
P=Alg(4,D); Q=Alg(2,D+1); mul=P.mul     # vars z1,z2,w1,w2
sqc=[1.]; 
for k in range(1,D+1): sqc.append(sqc[-1]*(k-1.5)/k)     # sqrt(1-t)
def compF(Fc,m):  # Q-series at m=(m1,m2)
    pw=[[P.one()],[P.one()]]
    for l in (0,1):
        for k in range(D): pw[l].append(mul(pw[l][-1],m[l]))
    r=np.zeros(P.n,complex)
    for i in range(D+1):
        t=np.zeros(P.n,complex);any_=False
        for j in range(D+1-i):
            a=Fc[Q.ix[(i,j)]]
            if a!=0: t=t+a*pw[1][j]; any_=True
        if any_: r+=mul(pw[0][i],t)
    return r
class Sys:
    def __init__(s,lam): s.lam=np.array(lam); s.S=P.E[:,:2]-P.E[:,2:]
    def rot(s,a,k=1): return a*np.prod(s.lam[None,:]**(k*s.S),axis=1)
    def g(s,p): return P.fun(sqc,mul(p[0],p[0])+mul(p[1],p[1]))
    def dS(s,F,y,yp):  # (d/dy S)(y,y'), S
        gy,gp=s.g(y),s.g(yp); G=gy+gp; Gi=P.inv(G); m=[mul(y[l]+yp[l],Gi) for l in (0,1)]
        f=compF(F,m); df=[compF(Q.d(F,l),m) for l in (0,1)]; r=f-mul(m[0],df[0])-mul(m[1],df[1]); gi=mul(P.inv(gy),r)
        return [df[l]-mul(y[l],gi) for l in (0,1)], mul(G,f)
    def E(s,F,p):
        a,_=s.dS(F,p,[s.rot(x) for x in p]); b,_=s.dS(F,p,[s.rot(x,-1) for x in p]); return [a[l]+b[l] for l in (0,1)]
    def solve(s,deg):
        F=np.zeros(Q.n,complex); F[0]=1; Fj=[1/(1+x.real) for x in s.lam]; F[Q.ix[(2,0)]],F[Q.ix[(0,2)]]=Fj
        p=[P.var(0)+P.var(2),P.var(1)+P.var(3)]; cs=[(1+x.real)/2 for x in s.lam]; solv=0
        for k in range(2,(deg+1)//2+1):
            if 2*k<=D:
                _,S=s.dS(F,p,[s.rot(x) for x in p])
                for i in range(k+1):
                    t=(i,k-i); F[Q.ix[(2*t[0],2*t[1])]]=-S[P.ix[t+t]]/(2*cs[0]**t[0]*cs[1]**t[1]*comb(2*t[0],t[0])*comb(2*t[1],t[1]))
            e=s.E(F,p); q=2*k-1
            if q>D: break
            for l in (0,1):
                for i in np.where(P.deg==q)[0]:
                    v=s.S[i]; mu=np.prod(s.lam**v); dn=Fj[l]*(mu+1/mu+2)-2
                    if abs(v[l])==1 and v[1-l]==0: solv=max(solv,abs(e[l][i])); continue
                    p[l][i]-=e[l][i]/dn
        return F,p,solv
def cf(pre,per):
    x=(per+sqrt(per*per+4))/2
    for a in reversed(pre): x=a+1/x
    return 1/x
if __name__=='__main__':
    al=[2*pi*cf([3,3],1),2*pi*cf([2,5],2)]; s=Sys([-np.exp(1j*a) for a in al])
    F,p,solv=s.solve(D); print('degree',D,'solvability defect',solv,'residual',max(abs(x[P.deg<=D-1]).max() for x in s.E(F,p)),'imag F',abs(F.imag).max())
    # to graph: X=grad F, Z=F-x.gradF ; find Z as series of X
    N=D-1; R=Alg(2,N); f=np.zeros(R.n,complex); X=[np.zeros(R.n,complex) for _ in (0,1)]
    for i,e in enumerate(R.B): f[i]=F[Q.ix[e]]
    for l in (0,1):
        dq=Q.d(F,l)
        for i,e in enumerate(R.B): X[l][i]=dq[Q.ix[e]]
    Z=f-R.mul(R.var(0),X[0])-R.mul(R.var(1),X[1]); lin=[X[0][R.ix[(1,0)]],X[1][R.ix[(0,1)]]]
    pw=[[R.one()],[R.one()]]
    for l in (0,1):
        for k in range(N): pw[l].append(R.mul(pw[l][-1],X[l]))
    out={}
    for i,e in enumerate(R.B):
        a=Z[i]/(lin[0]**e[0]*lin[1]**e[1]); out[e]=-2**sum(e)*a.real; Z=Z-a*R.mul(pw[0][e[0]],pw[1][e[1]])
    pub={4:'.50276 1.0749 1.8853',6:'.38788 1.1811 1.9557 3.6123',8:'.36853 1.5808 2.7866 4.5700 8.6479',10:'.39228 2.3233 4.4113 7.3709 12.080 23.183',
         12:'.44643 3.6066 7.3683 12.798 20.965 34.380 66.587',14:'.53202 5.8039 12.711 23.049 38.630 62.628 102.77 200.34'}  # arXiv:1612.00187, digits cut off, not rounded
    for k in range(4,N+1,2):
        print(k,'computed',' '.join('%.7g'%(out[(k-i,i)]/sqrt(comb(k,i))) for i in range(0,k+1,2))); print('  published',pub.get(k))
