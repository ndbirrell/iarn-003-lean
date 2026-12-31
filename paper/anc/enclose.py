"""Small integer fixed-point interval algebra. No outside packages.
Both endpoints are integers in units 10^-42. All discarded digits go outwards.
Transcendental operations used here are sqrt, integer powers, and log near 1.
"""
from fractions import Fraction as Q
from math import isqrt

S=10**42
def B(x,y=None):
    if isinstance(x,Box) and y is None: return x
    u,v=Q(x),Q(x if y is None else y)
    return Box((u*S).__floor__(),(v*S).__ceil__())

class Box:
    def __init__(self,l,h):
        assert type(l)==int and type(h)==int and l<=h
        self.l,self.h=l,h
    def __add__(s,a):
        a=B(a)
        return Box(s.l+a.l,s.h+a.h)
    __radd__=__add__
    def __neg__(s):
        return Box(-s.h,-s.l)
    def __sub__(s,a):
        return s+(-B(a))
    def __rsub__(s,a):
        return B(a)+(-s)
    def __mul__(s,a):
        a=B(a)
        prod=[x*y for x in (s.l,s.h) for y in (a.l,a.h)]
        return Box(min(prod)//S,-((-max(prod))//S))
    __rmul__=__mul__
    def __truediv__(s,a):
        a=B(a)
        assert a.l>0
        return s*Box((S*S)//a.h,-((-S*S)//a.l))
    def __rtruediv__(s,a):
        return B(a)/s
    def __pow__(s,n):
        assert type(n)==int and n>=0
        ans=B(1)
        a=s
        while n:
            if n&1: ans=ans*a
            a=a*a
            n//=2
        return ans
    def __abs__(s):
        if s.l>=0:return s
        if s.h<=0:return -s
        return Box(0,max(-s.l,s.h))
    def __lt__(s,a):
        return s.h<B(a).l
    def __gt__(s,a):
        return s.l>B(a).h
    def midpoint(s):
        return (s.h+s.l)/(2*S)
    def enclose(s,places=16):
        assert 0<places<42
        step=10**(42-places)
        def fmt(z):
            t=str(abs(z)).zfill(places+1)
            return ('-' if z<0 else '')+t[:-places]+'.'+t[-places:]
        return [fmt(s.l//step),fmt(-((-s.h)//step))]
    def __repr__(s):
        return str(s.enclose())
def rt(x):
    x=B(x)
    assert x.l>=0
    return Box(isqrt(x.l*S),isqrt(x.h*S)+1)

def logsmall(x):
    # log x = 2 atanh((x-1)/(x+1)). Last omitted tail < 1e-44 for |t|<.34.
    t=(B(x)-1)/(B(x)+1)
    assert abs(t)<'.34'
    u=t*t
    v=B(0)
    for k in reversed(range(50)):
        v=v*u+Q(2,2*k+1)
    assert 2*Q('.34')**101/(101*(1-Q('.34')**2))<Q('1e-44')
    return t*v+Box(-1,1)
def logthreshold():
    return 5*(3*logsmall(2)+logsmall(Q(5,4)))

def expect(dist,x):
    assert len(dist)==len(x)
    return sum((B(w)*e for w,e in zip(dist,x)),B(0))
if not __debug__:raise RuntimeError('Enable assertions')
