"""Design inputs transcribed from the two PDFs, not from any earlier code.
All calibration, stake, and probability calculations use exact rational numbers.
"""
from fractions import Fraction as Q
from collections import namedtuple

Design = namedtuple("Design", "key d N a b c A B C lam p weight stake gap gains law")
def numbers(s):
    return tuple(map(Q, s.split()))

def design(key):
    d = 8 if key.endswith("8") else 3
    if key in ("orig3","orig8"):
        a,b=numbers(".782533 6.259")
        if d==3:
            c=Q(".876")-a
            hg,hp,stake=numbers(".1 .2 .0024")
            lam=numbers(".76 .11 .115 .015")
            N=18000000
        else:
            c=3*(1-a)
            hg,hp,stake=numbers(".1 .05 .0015")
            lam=numbers(".75 .09 .12 .04")
            N=40000000
    elif key in ("new3","audit3"):
        a,b=numbers(".782435 6.028")
        c=Q(7,8)-a
        if key=="new3":
            hg,hp,stake=numbers(".12 .18 .0027")
            lam=numbers(".79 .10 .098 .012")
            N=13000000
        else:
            hg,hp,stake=numbers(".15 .2 .0015")
            lam=numbers(".60 .07 .08 .012 .22 .018")
            N=23000000
    elif key=="new8":
        a,b=numbers(".782595 4.057")
        c=3*(1-a)
        hg,hp,stake=numbers(".09 .043 .00215")
        lam=numbers(".78 .098 .092 .030")
        N=20000000
    else:
        raise ValueError(key)
    eg,ep=numbers(".000001 .0001" if d==3 else ".000001 .000001")
    p=numbers(".21406 .001 .00005 .003" if d==3 else ".21406 .001 .0001 .0005")
    B,C=b*(1+hg),c*(1+hp)
    bg,cp=b*(2+1/hg),c*(2+1/hp)
    weight=(Q(1),Q(8,5),B,C)
    A=a
    if key=="audit3":
        weight+=(bg*Q(5,4),cp*Q(5,4))
        p+=(eg,ep)
    else:
        A+=bg*eg+cp*ep
    assert len(weight)==len(lam)==len(p) and sum(lam)==1
    gap=1-A-sum(w*mu for w,mu in zip(weight,p))
    gains=tuple(1+stake*(gap+w/ell*(mu-x))
                for w,ell,mu in zip(weight,lam,p) for x in [0,1])
    law=tuple(ell*px for ell,mu in zip(lam,p) for px in (1-mu,mu))
    assert sum(law)==1 and min(gains)>0
    assert sum(g*r for g,r in zip(gains,law))==1+stake*gap
    return Design(key,d,N,a,b,c,A,B,C,lam,p,weight,stake,gap,gains,law)
if not __debug__:
    raise RuntimeError("Run without the -O flag.")
