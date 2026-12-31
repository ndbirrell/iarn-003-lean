"""Independent first-passage simulation. No probabilistic block skipping.
Python 3.12.16, NumPy 2.3.5. Default 12,000 paths per row. Use --paths 200 to test.
No original project modules are used. This check is not part of the proofs.
"""
import numpy as np
import math, argparse, json, platform
from spec import design

def trial(key,percent,tilt,npaths,alternative_N=None):
    model=design(key)
    N=alternative_N if alternative_N else model.N*percent//100
    # Reorder the outcomes, putting the most common in the residual category.
    order=np.argsort(np.array(model.law,float))
    real=np.array(model.law,float)[order]
    z=np.log1p(np.array([float(u-1) for u in model.gains])[order])
    lk=np.log1p(math.fsum(real*np.expm1(-tilt*z)))
    shifted=real*np.exp(-tilt*z-lk)
    shifted[-1]=1.0-math.fsum(shifted[:-1])
    assert min(shifted)>0
    seed=[802013,percent,int(key[-1]),['orig','new','audit'].index(key[:-1])]
    if alternative_N:seed+=[N]
    rng=np.random.Generator(np.random.Philox(seed))
    barrier=math.log(100000)
    stepmax=max(z)*(1+1e-11)
    assert stepmax>0
    # Limit block length using the largest possible positive increment.
    # A crossing before the last step in any batch is impossible in exact arithmetic.
    # Accumulate counts, compute current score from scratch after each batch.
    # Use the smallest integer k with k*stepmax >= gap, or the remaining steps.
    m=np.zeros(npaths,dtype=np.int64)
    counts=np.zeros((npaths,len(real)),dtype=np.int64)
    dist=np.full(npaths,barrier)
    values=np.zeros(npaths)
    start=0
    while len(m):
        size=np.minimum(np.ceil(dist/stepmax).astype(np.int64),N-m)
        assert np.all(size>=1)
        counts+=rng.multinomial(size,shifted)
        m+=size
        dist=barrier-np.sum(counts*z[None,:],axis=1)
        done=(m==N)&(dist>0)
        if np.any(done):
            batch=np.exp(lk*N+tilt*(barrier-dist[done]))
            values[start:start+len(batch)]=batch
            start+=len(batch)
        active=(m<N)&(dist>0)
        if not active.all():
            counts=counts[active]
            dist=dist[active]
            m=m[active]
    est=float(values.mean())
    se=float(values.std(ddof=1)/math.sqrt(npaths))
    return dict(key=key,N=N,paths=npaths,seed=seed,tilt=tilt,miss=est,se=se,
                approx_95pct=[est-1.96*se,est+1.96*se],shifted_misses=start)

if __name__=="__main__":
    ps=argparse.ArgumentParser()
    ps.add_argument("--paths",type=int,default=12000)
    ps.add_argument('--longer',action='store_true')
    a=ps.parse_args()
    if a.longer:
        for key,N,tilt in [('new3',14500000,.61),('new8',21500000,.61)]:
            print(json.dumps(trial(key,100,tilt,a.paths,N)),flush=True)
        raise SystemExit(0)
    rows=[]
    for key,pct,tilt in [('orig3',60,.32),('orig8',60,.32),('orig3',100,.61),
                          ('orig8',100,.59),('new3',100,.58),('new8',100,.56),('audit3',100,.5)]:
        r=trial(key,pct,tilt,a.paths)
        rows.append(r)
        print(json.dumps(r),flush=True)
    print('Versions',platform.python_version(),np.__version__)
