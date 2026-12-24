import sys; sys.argv=[sys.argv[0],'9']
from ndim_solve import *
al=[2*pi*cf([3,3],1),2*pi*cf([2,5],2)]; s=Sys([-np.exp(1j*a) for a in al]); lam=s.lam
F0,p0,_=s.solve(D)
sw=np.array([P.ix[(e[2],e[3],e[0],e[1])] for e in P.B]); rng=np.random.default_rng(3)
def par(l): return (P.deg>=3)&((P.E[:,l]+P.E[:,l+2])%2==1)&((P.E[:,1-l]+P.E[:,3-l])%2==0)
def mm(A,B): return [[sum(mul(A[i][k],B[k][j]) for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]
def minv(A):
    n=len(A); A0=np.array([[A[i][j][0] for j in range(n)] for i in range(n)]); I0=np.linalg.inv(A0)
    c=lambda M:[[M[i][j]*P.one() for j in range(n)] for i in range(n)]
    N=mm(c(I0),A); N=[[ (i==j)*P.one()-N[i][j] for j in range(n)] for i in range(n)]
    R=c(np.eye(n)); 
    for _ in range(D): R=mm(N,R); R=[[R[i][j]+(i==j)*P.one() for j in range(n)] for i in range(n)]
    return mm(R,c(I0))
def hmat(F,y,yp):
    gy,gp=s.g(y),s.g(yp); Gi=P.inv(gy+gp); m=[mul(y[l]+yp[l],Gi) for l in (0,1)]; gyi,gpi=P.inv(gy),P.inv(gp)
    H=[[compF(Q.d(Q.d(F,a),b),m) for b in (0,1)] for a in (0,1)]
    dm=[[mul(Gi,(a==k)*P.one()+mul(m[a],mul(yp[k],gpi))) for k in (0,1)] for a in (0,1)]
    r=[-sum(mul(m[a],H[a][b]) for a in (0,1)) for b in (0,1)]
    return [[sum(mul(H[j][b]-mul(mul(y[j],gyi),r[b]),dm[b][k]) for b in (0,1)) for k in (0,1)] for j in (0,1)]
cs=[(1+x.real)/2 for x in lam]
def table(F,p):
    y,yp=p,[s.rot(x) for x in p]; _,S=s.dS(F,y,yp); G=s.g(y)+s.g(yp); Gi=P.inv(G); m=[mul(y[l]+yp[l],Gi) for l in (0,1)]
    dF=np.zeros(Q.n,complex)
    for k in range(1,D//2+1):
        T=S+mul(G,compF(dF,m))
        for i in range(k+1):
            t=(i,k-i); dF[Q.ix[(2*t[0],2*t[1])]]-=T[P.ix[t+t]]/(2*cs[0]**t[0]*cs[1]**t[1]*comb(2*t[0],t[0])*comb(2*t[1],t[1]))
    return dF
ok=P.deg<=D-3; nrm=lambda L:max(np.abs(x[ok]).max() for x in L)
def step(F,p):
    F1=F+table(F,p); e=s.E(F1,p)
    ph=[s.rot(x,-1) for x in p]; Dp=[[P.d(x,v) for v in range(4)] for x in ph+p]; DpR=[[s.rot(x) for x in r] for r in Dp]
    h=hmat(F1,p,[s.rot(x) for x in p]); hF=mm(minv(h),[[x] for x in e]); z=np.zeros(P.n,complex)
    t=mm(minv(DpR),[[z],[z],[-hF[0][0]],[-hF[1][0]]]); V=[];obs=0
    mu=np.prod(lam[None,:]**s.S,axis=1)
    for a in range(4):
        l=a%2; sg=1 if a<2 else -1; dn=mu-lam[l]**sg; res=(s.S[:,l]==sg)&(s.S[:,1-l]==0)
        obs=max(obs,np.abs(t[a][0][res&ok]).max()); v=np.where(res,0,t[a][0]/np.where(res,1,dn)); V.append([v])
    u=[x[0] for x in mm(Dp,V)[2:]]; u=[(x+x[sw])/2 for x in u]
    return F1,[p[l]+u[l] for l in (0,1)],nrm(e),obs
print('eta        |E before|   |E after table|  obstruction   |E after step|')
dF=np.zeros(Q.n,complex)
for i,e in enumerate(Q.B):
    if sum(e)>=4 and e[0]%2==0 and e[1]%2==0: dF[i]=rng.normal()
dp=[]
for l in (0,1):
    x=np.where(par(l),rng.normal(size=P.n),0).astype(complex); dp.append((x+x[sw])/2)
for eta in (1e-3,1e-4,1e-5,1e-6):
    F=F0+eta*dF; p=[p0[l]+eta*dp[l] for l in (0,1)]; b=nrm(s.E(F,p)); F1,p1,e1,ob=step(F,p); print('%.0e %14.3e %14.3e %14.3e %14.3e'%(eta,b,e1,ob,nrm(s.E(F1,p1))))
