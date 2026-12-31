"""Nonconvex falsification attempts, never used in the analytic enclosures.
Run python challenges.py. Requires only NumPy. All random seeds are fixed.
"""
import numpy as np
from numpy.linalg import eigh,eigvalsh
import json

rng=np.random.default_rng(239401)
# Four equally likely letters. Each question splits them into two pairs.
F=np.array([[1,1,1],[1,-1,-1],[-1,1,-1],[-1,-1,1]],float)
def adj(M): return M.swapaxes(-1,-2).conj()
def length(v):return np.sqrt((v.conj()*v).real.sum(axis=-1))
def unit(v):return v/length(v)[...,None]
def sample(n,d):
    return unit(rng.standard_normal((n,4,d))+1j*rng.standard_normal((n,4,d)))
def operators(v):
    rho=v[:,:,:,None]*v[:,:,None,:].conj()
    return np.einsum('ij,nixy->njxy',F/4,rho)
def success(v):return .5+np.abs(eigvalsh(operators(v))).sum(axis=(-2,-1))/6
def rank_search(b,n=128,iterations=110):
    # Maximize p-bq over pure states and three 4D observables by exact
    # alternating subproblem maximizers. No exclusion term: a harder upper test.
    v=sample(n,4)
    v[:n//2,:,-1]*=.03
    v=unit(v)
    eye=np.eye(4)
    def q(v):return (np.abs(v[:,:,-1])**2).mean(axis=1)
    def merit(v):return success(v)-b*q(v)
    # Include an exact trine reference and a nearly orthogonal initial tuple.
    v[0]=[[0,0,1,0],[1,0,0,0],[-.5,np.sqrt(.75),0,0],[-.5,-np.sqrt(.75),0,0]]
    v[1]=unit(eye+v[1]*.02)
    prev=merit(v)
    assert abs(prev[0]-.875)<1e-12
    for _ in range(iterations):
        eig,U=eigh(operators(v))
        signs=np.array([-1.,-1.,1.,1.])
        O=(U*signs)@adj(U)
        H=np.einsum('ij,njxy->nixy',F/6,O)
        H[:,:,-1,-1]-=b
        v=eigh(H)[1][:,:,:,-1]
        # Take the span of the top three eigenvectors as optimal plane.
        basis=eigh(v.swapaxes(1,2)@v.conj())[1][:,:,::-1]
        v=v@basis.conj()
        curr=merit(v)
        assert np.all(curr>prev-5e-12)
        prev=curr
    i=int(np.argmax(prev))
    return dict(b=b,maximum_found=float(prev[i]),p=float(success(v)[i]),q=float(q(v)[i]),starts=n,iterations=iterations)
def geometry(n=24000):
    # Construct chosen (not optimized) two-planes with at most .005 outside.
    # Projected selected triples lie at a common latitude. The sets include
    # equilateral, coincident, asymmetric, and almost coincident triples.
    z0=np.r_[np.zeros(n//4),np.full(n//4,1/3),rng.uniform(0,1,n//2)]
    ang=rng.uniform(-np.pi,np.pi,(n,3))
    ang[::3]=[0,2*np.pi/3,4*np.pi/3]
    ang[1::7]*=1e-6
    ang[2::17]=0.
    v=sample(n,2)
    v[:,1:,0]=np.sqrt((1+z0[:,None])/2)
    v[:,1:,1]=np.sqrt((1-z0[:,None])/2)*np.exp(1j*ang)
    v[::2,0]=[0,1]
    s=unit(sample(n,4))
    s[::3,:,1:]=0
    s[::3,:,0]=np.exp(1j*rng.uniform(0,6.28,(len(s[::3]),4)))
    tbar=np.exp(rng.uniform(np.log(1.e-7),np.log(.005),n))
    tbar[::3]=.005
    alloc=rng.dirichlet([.4]*4,n)
    alloc[::7]=[0,1/3,1/3,1/3]
    alloc[1::7]=[0,1,0,0]
    leak=4*alloc*tbar[:,None]
    states=np.concatenate([v*np.sqrt(1-leak[:,:,None]),s*np.sqrt(leak[:,:,None])],axis=2)
    assert np.max(np.abs(length(states)-1))<1e-13
    s_z=1-np.maximum(1-3*z0,0)**2/16
    k=np.abs(eigvalsh(operators(v))).sum(axis=-1)**2
    V=np.sum((k-k.mean(axis=1)[:,None])**2,axis=1)
    cov=s_z+3*V/8-k.sum(axis=1)
    p=success(states)
    R=.5+.5*np.sqrt(s_z/3)
    slack=R+1.52*tbar-p
    assert min(cov)>-1e-12 and min(slack)>-1e-12
    # The chosen triple need not be in general position. No plane is inferred
    # from numerical differences of nearly identical state vectors.
    return dict(N=n,ambient=6,worst_dispersion_slack=float(min(cov)),
        worst_success_slack=float(min(slack)),max_lift_per_q=float(max((p-R)/tbar)))

def structured():
    # Reconstruct the four-dimensional witness with an explicit frame,
    # without a Gram approximation. Index 0 is the omitted label.
    B=147/134; c=np.sqrt((B-.08)*.92/B)
    u=np.exp(2j*np.pi*np.arange(3)/3)
    states=np.zeros((4,4),complex)
    states[0]=[0,c,0,np.sqrt(1-c*c)]
    states[1:,:3]=np.array([9*u,np.full(3,7),2*u.conj()]).T/np.sqrt(134)
    read=np.array([u,np.full(3,-1.),-u.conj()]).T/np.sqrt(3)
    assert np.max(abs(read@adj(read)-np.eye(3)))<1e-13
    L=float(np.sum(abs(np.sum(read.conj()*states[1:,:3],axis=1))**2))
    p=float(success(states[None,:,:])[0])
    e=float(eigvalsh(states@adj(states)/4)[:2].sum())
    assert p-.95*e>.79157 and L<1e-25
    # A basis-only audit misses an exterior superposition completely.
    ext=np.ones(5)/np.sqrt(5)
    E=np.eye(5)-np.outer(ext,ext)
    assert np.allclose(np.diag(E),.8) and abs(ext@E@ext)<1e-14
    return dict(p=p,L=L,e=e,p_minus_095e=p-.95*e,audit_eigenvalues=eigvalsh(E).tolist())

if __name__=='__main__':
    if not __debug__:raise RuntimeError("Enable assertions")
    rows=[]
    for b,a in [(.95,.895775),(1.125,.88975),(1.625,.88975),(6.,.875)]:
        out=rank_search(b)
        out['bound']=a
        assert out['maximum_found']<=a+1.e-11
        rows.append(out)
    print(json.dumps(dict(rank=rows,plane=geometry(),witness=structured(),numpy=np.__version__),indent=2))
