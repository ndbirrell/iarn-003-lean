"""Floating-point stress tests of proposed refinements, separate from the interval certificates."""
import numpy as np
from numpy.linalg import eigh,eigvalsh,norm
rng=np.random.default_rng(1257145)
sign=np.array([[1,1,1],[1,-1,-1],[-1,1,-1],[-1,-1,1]])
def gram(v):
    return (v.T.conj()@v)/4
def differences(v):
    return [(v*sgn)@v.T.conj()/4 for sgn in sign.T]
def score(v):
    return .5+sum(abs(eigvalsh(m)).sum() for m in differences(v))/6
def pure(d):
    v=rng.normal(size=(d,4))+1j*rng.normal(size=(d,4))
    return v/norm(v,axis=0)
def witness():
    o=np.exp(2j*np.pi/3)
    B=147/134
    c=np.sqrt((B-.08)*.92/B)
    states=np.zeros((4,4),complex)
    states[:,0]=[0,c,0,np.sqrt(1-c*c)]
    effects=np.zeros((4,3),complex)
    for j in range(1,4):
        states[:,j]=np.array([9*o**j,7,2*o**(-j),0])/np.sqrt(134)
        effects[:,j-1]=np.array([o**j,-1,-o**(-j),0])/np.sqrt(3)
    assert np.max(abs(effects.conj().T@effects-np.eye(3)))<1e-12
    L=norm(np.diag(effects.conj().T@states[:,1:]))**2
    e=eigvalsh(gram(states))[:2].sum()
    p=score(states)
    assert L<1e-24 and abs(e-.04238805970149254)<1e-12 and p-.95*e>.79157
    print('explicit zero-loss witness, p, q, L',p,e,L)
def stress(n=3000):
    for _ in range(n):
        p,q=pure(2),pure(2)
        cost=.005*rng.random()
        t=rng.dirichlet([.55]*4)*4*cost
        orig=np.vstack([p*np.sqrt(1-t),q*np.sqrt(t)])
        ss=np.array([2*(p[0].conj()*p[1]).real,2*(p[0].conj()*p[1]).imag,abs(p[0])**2-abs(p[1])**2]).T
        normal=np.cross(ss[2]-ss[1],ss[3]-ss[1])
        if norm(normal)<1e-11:continue
        z=min(1/3,abs(ss[1]@normal/norm(normal)))
        S0=1-(1-3*z)**2/16
        k=np.array([abs(eigvalsh(m)).sum()**2 for m in differences(p)])
        assert k.sum()<=S0+3/8*norm(k-k.mean())**2+1e-12
        assert score(orig)<=.5+.5*np.sqrt(S0/3)+1.52*cost+1e-12
        v=pure(4)
        e=eigvalsh(gram(v))[0]
        a=score(v)
        assert a<=min(.875+6*e,.88975+1.125*e,.895775+.95*e)+1e-12
    print('PASS',n,'plane tuples and',n,'ambient rank-three tests')
if __name__=='__main__':
    witness()
    stress()
