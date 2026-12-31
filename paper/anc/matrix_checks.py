"""Optional matrix checks, deterministic seed. Not an optimisation certificate."""
import numpy as np
from checks import cyclic
if not __debug__:
    raise RuntimeError("Please run with assertions enabled")
rng = np.random.default_rng(101923)
I,ev,tr=np.eye,np.linalg.eigvalsh,np.trace
def rnd(d,n):
    return rng.normal(size=(d,n))+1j*rng.normal(size=(d,n))
def out(x):
    return np.outer(x,x.conj())
def unit(x):
    return x/np.linalg.norm(x)
def density(d):
    X=rnd(d,d)
    G=X@X.conj().T
    return G/tr(G).real
def decoder(columns):
    rho=np.array([out(x) for x in columns.T])
    M=np.array([(2*rho[i]-sum(rho[:3])+rho[3])/4 for i in range(3)])
    return .5+np.abs(ev(M)).sum()/6
def sig(e,z):
    V=4*e
    A=(3-V)*(1+z)/2
    B=3-V-A
    U=np.fft.fft(I(3))/np.sqrt(3.)
    cols=np.column_stack((np.diag(np.sqrt([A,B,V]))@U,I(3)[:,1]))
    excl=np.diag([1,-1,-1])@U
    L=np.linalg.norm(np.diag(excl.conj().T@cols[:,:3]))**2
    p=decoder(cols)
    x,y,_=cyclic(str(e),str(z),'.2')
    assert abs(p-x.out())+abs(L-y.out())<1e-12
    assert abs(np.sum(abs(cols[2,:])**2)/4-e)<1e-12
def gram():
    G=(16*I(4)-np.ones((4,4)))/15
    e,U=np.linalg.eigh(G)
    X=np.diag(np.sqrt(e))@U.T
    p=decoder(X)
    assert abs(e[0]/4-.2)<1e-12 and abs(p-(.5+4/15+np.sqrt(4/75)))<1e-12
    a=(np.sqrt(13/15)+np.sqrt(17/15))/2
    b=(np.sqrt(13/15)-np.sqrt(17/15))/2
    Y=np.array([[0,b,a],[a,0,b],[b,a,0]])
    assert np.linalg.norm(Y.T@Y-G[:3,:3])<1e-12
    assert np.linalg.norm(np.diag(Y))<1e-12
def trine():
    X=np.zeros((3,4),complex)
    X[:2,:3]=np.fft.fft(I(3))[:2]/np.sqrt(2)
    X[2,3]=1
    assert abs(decoder(X)-.875)<1e-12
    E=[(np.diag([1,1,0])-out(x))*2/3 for x in X[:,:3].T]
    E[0]+=np.diag([0,0,1])
    assert np.linalg.norm(sum(E)-I(3))<1e-12
    assert sum(abs(tr(E[i]@out(X[:,i]))) for i in range(3))<1e-12
def check(d):
    R=density(d)
    r=ev(R)[::-1]
    # A generally noncommuting POVM with one invalid effect.
    U=np.linalg.qr(rnd(d*d,d))[0].reshape(d,d,d)
    E=U.conj().transpose(0,2,1)@U
    S=E[0]
    # Unequal auxiliary frequencies, fixed S, and the minimum over all S.
    pi=np.sort(rng.random(d-2))
    pi/=pi.sum()
    success=pi@ev(E[1:-1])[:,-1]
    sval=ev(S)[::-1]
    assert 1-success>=pi@sval[2:]-1e-12
    b,c=rng.random(2)
    opt=np.minimum(b*r[2:],c*pi).sum()
    ranks=min(b*r[k:].sum()+c*pi[:k-2].sum() for k in range(2,d+1))
    assert abs(opt-ranks)<1e-12
    assert b*(1-tr(S@R).real)+c*(1-success)>=opt-1e-12
    # qutrit Gram identities for arbitrary complex unit vectors.
    V=np.stack([unit(rnd(3,1).ravel()) for j in range(3)],axis=1)
    A=V@V.conj().T
    P=np.array([out(v) for v in V.T])
    eig=ev(A-2*P)
    t,u,w=ev(A)[::-1]
    r=-eig[:,0]
    for j,z in enumerate(r):
        assert z>=-1e-12 and abs(tr(np.linalg.solve(A+z*I(3),P[j]))-.5)<1e-8
    assert max(eig[:,2].sum()-w,t+r.sum())<=4.5+1e-12
    # Four pure letters, then determinant and rank-three inequalities.
    X=np.stack([unit(rnd(4,1).ravel()) for _ in range(4)],axis=1)
    rho=np.array([out(x) for x in X.T])
    spectrum=ev(rho.mean(axis=0))
    delta=1-2*spectrum[:2].sum()
    Z=0
    for i in range(3):
        M=(2*rho[i]-sum(rho[:3])+rho[3])/4
        lam=ev(M)
        assert abs(lam.prod()-spectrum.prod())<1e-12
        k=np.sum(abs(lam))**2
        assert sum(lam**2)>=(3*k-1+delta**2)/8-1e-12
        Z+=k
    assert Z<=3-5*delta**2/3+1e-12
    assert decoder(X)<=.88975+13/8*spectrum[0]+1e-12
def facet():
    # Attaining deterministic strategies at the classical trit facet.
    H=np.array([[1,1,1],[1,-1,-1],[-1,1,-1],[-1,-1,1]])
    points=[]
    for i in range(4):
        for j in range(i+1,4):
            diff=np.flatnonzero(H[i]!=H[j])
            for signs in ((1,1),(1,-1),(-1,1),(-1,-1)):
                P=H.copy()
                P[i,diff]=P[j,diff]=signs
                P=(P+1)/2
                assert (P*H).sum()==4
                points.append(P.ravel())
    assert np.linalg.matrix_rank(np.array(points)-points[0])==11
if __name__=='__main__':
    for e,z in [(.00095,.13),(.0001,.158),(.000784,.173),(.00126,.136)]:
        sig(e,z)
    trine()
    gram()
    facet()
    for d in (3,4,5,8):
        for _ in range(500):
            check(d)
    print('PASS: trit facet, trine, four cyclic examples, Gram example, 2000 random cases.')
