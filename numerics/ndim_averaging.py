# n=2 averaging operator: column sums of P-P0 relative to diagonal, polydisc vs ball weights
import numpy as np
from math import lgamma,log,exp
from concurrent.futures import ProcessPoolExecutor
rng=np.random.default_rng(1)
def coef():           # cubic perturbation of zeta_1 with zero sum on z=w
    c=rng.normal(size=5); c[:3]-=c[:3].mean(); c[3:]-=c[3:].mean(); return c/np.abs(c).sum()
A=coef();B=coef()
def y(c,z1,w1,z2,w2): # odd in (z1,w1), even in (z2,w2), swap symmetric; each group equals 2 at z=w=1
    return (c[0]*(z1*z2**2+w1*w2**2)+c[1]*(z1*w2**2+w1*z2**2)+c[2]*(z1+w1)*z2*w2+c[3]*(z1**3+w1**3)+c[4]*z1*w1*(z1+w1))/2
lp=lambda n: lgamma(2*n+1)-2*lgamma(n+1)-n*log(4)
xl=lambda a: a*log(a) if a>0 else 0.
def col(arg):
    s1,s2,eps,Nc=arg; S=s1+s2
    R=np.array([(s1+.5)/(S+1),(s2+.5)/(S+1)])         # tori where the ball weight of c^s concentrates (r=1)
    out={}
    for name,Rad in (('ball',R),('poly',np.array([1.,1.]))):
        ph=2*np.pi*np.arange(Nc)/Nc; M=4*(max(s1,s2)+12); b=2*np.pi*(np.arange(M))/M
        b1,b2=np.meshgrid(b,b,indexing='ij'); G=np.zeros((Nc,Nc),complex)
        for i in range(Nc):
            r1=np.sqrt(Rad[0])*np.exp(.5j*ph[i]); z1,w1=r1*np.exp(1j*b1),r1*np.exp(-1j*b1)
            for k in range(Nc):
                r2=np.sqrt(Rad[1])*np.exp(.5j*ph[k]); z2,w2=r2*np.exp(1j*b2),r2*np.exp(-1j*b2)
                G[i,k]=np.mean(((z1+w1)/2+eps*y(A,z1,w1,z2,w2))**(2*s1)*((z2+w2)/2+eps*y(B,z2,w2,z1,w1))**(2*s2))
        F=np.fft.fft2(G)/Nc**2; tot=0
        for t1 in range(Nc):
            for t2 in range(Nc):
                T=t1+t2
                if T<S or T>S+Nc//2-1: continue
                a=abs(F[t1%Nc,t2%Nc]) ; pt=lp(t1)+lp(t2)
                if (t1,t2)==(s1,s2): a=abs(F[t1,t2]-exp(lp(s1)+lp(s2))*Rad[0]**s1*Rad[1]**s2)
                la=log(a+1e-300)-t1*log(Rad[0])-t2*log(Rad[1])
                if name=='ball': w=xl(t1)+xl(t2)-xl(T)-xl(s1)-xl(s2)+xl(S)
                else: w=0
                if a<1e-15*abs(F).max(): continue
                tot+=exp(la+w-pt)
        out[name]=tot
    return s1,s2,out['ball'],out['poly']
if __name__=='__main__':
    eps=0.05; L=[(2,0),(4,0),(6,0),(8,0),(12,0),(16,0),(20,0),(24,0),(4,1),(8,1),(16,1),(24,1),(24,3),(4,4),(8,8),(12,12),(16,4),(1,16),(0,16),(0,24)]
    with ProcessPoolExecutor(6) as ex:
        print('eps',eps,' s1 s2  ball/eps  polydisc/eps')
        for r in ex.map(col,[(a,b,eps,48) for a,b in L]): print('%3d %3d %10.3f %14.3f'%(r[0],r[1],r[2]/eps,r[3]/eps),flush=True)
