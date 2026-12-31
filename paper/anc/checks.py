"""Exact checks for the manuscript on labeled auxiliary states.
Python 3.10+, standard library. Use python checks.py (no optimization flag).
No search and no data files are needed. Fractions govern all assertions.
"""
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
import json,sys

if not __debug__:
    raise RuntimeError("Please run with assertions enabled")
S=10**40
def I(x):
    return x if isinstance(x,Interval) else Interval(F(x))

class Interval:
    """Rational intervals with explicit outward-rounded square roots."""
    def __init__(self,a,b=None):
        self.lo=F(a)
        self.hi=self.lo if b is None else F(b)
        assert self.lo<=self.hi
    def __add__(x,y):
        y=I(y)
        return Interval(x.lo+y.lo,x.hi+y.hi)
    __radd__=__add__
    def __neg__(x):
        return Interval(-x.hi,-x.lo)
    def __sub__(x,y):
        return x+(-I(y))
    def __rsub__(x,y):
        return I(y)+(-x)
    def __mul__(x,y):
        y=I(y)
        vals=[u*v for u in (x.lo,x.hi) for v in (y.lo,y.hi)]
        return Interval(min(vals),max(vals))
    __rmul__=__mul__
    def __truediv__(x,y):
        y=I(y)
        assert y.lo>0 or y.hi<0
        return x*Interval(1/y.hi,1/y.lo)
    def __rtruediv__(x,y):
        return I(y)/x
    def __pow__(x,n):
        assert n==2
        return x*x
    def __lt__(x,y):
        return x.hi<I(y).lo
    def __gt__(x,y):
        return x.lo>I(y).hi
    def absmax(x):
        return max(abs(x.lo),abs(x.hi))
    def out(x):
        return float((x.lo+x.hi)/2)

def root(t):
    x=I(t)
    assert x.lo>=0
    f=lambda a:isqrt((a.numerator*S*S)//a.denominator)
    return Interval(F(f(x.lo),S),F(f(x.hi)+1,S))

def J(u):
    z=u*root(2-u*u)
    r=root((1-(1-3*z)**2/16)/3)
    return (1+r)/2,(1-3*z)*(1-u*u)/(16*r*root(2-u*u))

def constants():
    # Arithmetic in the qutrit and rank-three bounds.
    assert 27**2<4*7*27
    q0=F('.068')
    assert (I(1)/2+root(5)/8)>'.7795'
    assert (1+F('.7795'))/2==F('.88975')
    assert F('.88975')+F(13,8)*q0>1
    assert 216*q0<36*(F('.38975')+F(13,8)*q0)
    k=F(13,8)-F(2,3)
    A,B,C=27*k*k+128,54*k*F('.38975')-28,27*F('.38975')**2-4
    assert (A,B,C)==tuple(map(F,('152.796875','-7.8304375','.1014366875')))
    assert B*B-4*A*C==F('-.681084')<0
    assert 4-3*(3-root(8))>root(12)
    assert F(5,3)<3*root(5)/4
    assert root(1-root(8)/3)<F(1,4)
    u=I('.1058177816038')
    j,d=J(u)
    a0=j-u*u/5
    upper=a0+(d-2*u/5).absmax()/4
    assert a0>'.78367054121' and upper<'.78367054122'
    lines=[]
    for gamma,u,a,b in [('0.2','.11232','.783916','5.479'),
                        ('0.4','.075','.782533','6.259')]:
        g,u=I(gamma),I(u)
        h=I('.01')
        J0,D=J(u)
        intercept=J0-D*u+D*D/(4*g)+D*h/root(3)
        slope=3+4*D+D/(h*root(3))
        assert D>0 and intercept<a and slope<b
        lines.append(dict(gamma=g.out(),u=u.out(),D=D.out(),
                       intercept=intercept.out(),slope=slope.out()))
    return dict(a0=a0.out(),tangents=lines)

def cyclic(e,z,gamma):
    e,z=F(e),F(z)
    C=4*e
    A=(3-C)*(1+z)/2
    B=3-C-A
    assert A>B>1>C>0
    def f(t):
        return 2*(A/(A+t)+B/(B-1+t)+C/(C+t))-3
    lo,hi=F(0),F(3)
    assert f(lo)>0>f(hi)
    for _ in range(130):
        mid=(lo+hi)/2
        if f(mid)>0:
            lo=mid
        else:
            hi=mid
    assert f(lo)>0>=f(hi)
    p=(I(2)+Interval(lo,hi))/4
    L=(root(A)-root(B)-root(C))**2/3
    return p,L,p-F(gamma)*L

def witnesses():
    rows=[]
    for g,e,z,a,b,r,cut in [
        ('.2','.000784','.173','.783916','5.479','.000115','.784368'),
        ('.4','.00126','.136','.782533','6.259','.00018','.7833679')]:
        p,L,t=cyclic(e,z,g)
        secant=t-F(13,8)*F(e)
        max_base=F(a)+(F(b)-F(13,8))*F(r)
        assert max_base<F(cut) and secant>F(cut)
        rows.append(dict(gamma=g,p=p.out(),L=L.out(),score=t.out(),
                         left=float(max_base),right=secant.out()))
    p,L,t=cyclic('.0001','.158','.2')
    assert t>'.7842375' and t<1
    th=I('.005')
    lower=th+(1-th)*t
    upper=F('.782533')+F('6.259')*F('.0001')+F('.217467')*th
    assert lower>'.785316' and upper.lo==F('.784246235')==upper.hi
    assert F('.0043')+F('.9957')*F('.7842375')>F('.78514')
    assert F('.782533')+F('6.259')*F('.0001')+F('.217467')*F('.0054')<F('.78434')
    # Feasible null can lower either game score to the target via random answers.
    p2,L2,_=cyclic('.00095','.13','.2')
    assert p2>'.7861660' and L2<'.0031890'
    g4=I('.5')+F(4,15)+root(F(4,75))
    roof=I('.75')+root(F(73,75))/4
    assert g4>'.9976067' and roof<'.996645' and g4-roof>'.0009617'
    return dict(secants=rows,cyclic=t.out(),L=L.out(),p=p.out(),mixture=lower.out(),
                tuned_upper=upper.out(),rank_three=g4.out(),two_rank_upper=roof.out(),
                attack_p=p2.out(),attack_L=L2.out())

def exp_minus_upper(x):
    """Bound exp(-x) by a finite positive-series lower bound on exp(x)."""
    assert x>0
    # Round x downward to limit denominator growth, then sum positive terms.
    n=10**22
    x=F((x*n).__floor__(),n)
    term=total=F(1)
    for i in range(1,121):
        term=term*x/i
        total+=term
    return 1/total

def design(d):
    a,b=F('.782533'),F('6.259')
    eg,h=F('1e-6'),F('.1')
    if d==3:
        ep,k=F('.0001'),F('.2')
        c=F('.875')-a+F('.001')
        prob='.76 .11 .115 .015'
        means='.21406 .001 .00005 .003'
        stake,N,limit=F('.0024'),18000000,F('.006911')
    else:
        assert d==8
        ep,k=F('1e-6'),F('.05')
        c=3*(1-a)
        prob='.75 .09 .12 .04'
        means='.21406 .001 .0001 .0005'
        stake,N,limit=F('.0015'),40000000,F('.009636')
    A=a+b*(2+1/h)*eg+c*(2+1/k)*ep
    B=b*(1+h)
    C=c*(1+k)
    w=[F(1),F('1.6'),B,C]
    pi=list(map(F,prob.split()))
    p=list(map(F,means.split()))
    assert sum(pi)==1 and all(x>0 for x in pi)
    assert 1-p[0]-w[1]*p[1]==F('.78434')
    gap=1-A-sum(x*y for x,y in zip(p,w))
    assert gap>0
    if d==3:
        targets=('.7826735349','6.8849','.1121604','.0009857389')
    else:
        targets=('.782622460822','6.8849','.68502105','.000686538653')
    assert [A,B,C,gap]==list(map(F,targets))
    ends=[]
    moment=I(0)
    for i in range(4):
        g0,g1=[1+stake*(gap+w[i]*(p[i]-x)/pi[i]) for x in (0,1)]
        assert g0>g1>0
        ends.append([float(g0),float(g1)])
        moment+=pi[i]*((1-p[i])/root(g0)+p[i]/root(g1))
    assert moment<1
    # log x <= x-1. The output is an outward bound before display rounding.
    miss=root(100000)*exp_minus_upper(N*(1-moment.hi))
    assert miss<limit
    return dict(d=d,A=float(A),B=float(B),C=float(C),gap=float(gap),
        branch_probabilities=list(map(float,pi)),alternative=list(map(float,p)),
        stake=float(stake),N=N,factors=ends,moment=moment.out(),
        miss_bound=float(miss.hi),certified_below=str(float(limit)))

def run():
    return dict(constants=constants(),witnesses=witnesses(),designs=[design(3),design(8)])
if __name__=='__main__':
    data=json.dumps(run(),indent=2)+'\n'
    if '--save' in sys.argv:
        Path(__file__).with_name('results.json').write_text(data, encoding='utf-8')
    print(data,end='')
