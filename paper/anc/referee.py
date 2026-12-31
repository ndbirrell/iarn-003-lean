"""Independent scalar checks using spec.py and enclose.py.
Run python referee.py. Python standard library only, assertions required.
Theorems still require mathematical proof. All comparisons use rational data
or outward fixed-point enclosures. Conversion to float is for display only.
"""
from math import comb
from fractions import Fraction as Q
from spec import design
from enclose import B,Box,S,rt,logsmall,logthreshold,expect
import json

def ranks():
    result={}
    # Initial rank-three bound, and the one, two, three zero-middle reductions.
    c,b,xmax=Q('.38975'),Q(13,8),Q('.068')
    assert 216*xmax<36*(c+b*xmax) and c+b*xmax>Q(1,2)
    k=b-Q(2,3)
    assert (54*c*k-28)**2-4*(128+27*k*k)*(27*c*c-4)==Q('-.681084')
    r=Q(3,10)
    cases=[B(Q(1,2)+(Q(2,3)+Q(22,3)*r*r-((1-2*r)/3)**2)/(12*r))]
    cases.extend((3+rt(Q(2,3)*(8-Q(2*j,3))))/6 for j in [2,3])
    assert all(v<Q(7,8)-Q(j,90) for j,v in enumerate(cases,1))
    result['middle_deficits']=[(Q(7,8)-Q(j,90)-v).enclose() for j,v in enumerate(cases,1)]

    # Reconstruct polynomial tests by clearing denominators in the AM-GM residual.
    # Interpolate via five samples, then certify positivity by the convex-hull
    # property of the degree-four Bernstein basis after affine substitution.
    u=Q(31,100)
    def polynomials(t):
        v=(u+33*t*t)/3
        x=33*((1-4*t)**2*v-24*t*t*v+72*u*t*t)-96*u*v
        line=lambda alpha,beta: v*(3*alpha+6*beta*t-3*(u+v)-(1-t)**2/(3*u))-t*(1-t)
        return [x,line(Q('.7795'),Q('1.125')),line(Q('.79155'),Q('.95'))]
    def bernstein(i,l,h):
        # Interpolate each polynomial in local coordinate x=(t-l)/(h-l)
        p=[Q(0)]*5
        for j in range(5):
            r=[polynomials(l+j*(h-l))[i]]
            for k in range(5):
                if k!=j:
                    r=[(a-k*b)/(j-k) for a,b in zip([0]+r,r+[0])]
            p=[a+b for a,b in zip(p,r)]
        coeff=[sum(p[j]*Q(comb(k,j),comb(4,j)) for j in range(k+1)) for k in range(5)]
        z=Q(3,7)
        assert sum(comb(4,j)*b*z**j*(1-z)**(4-j) for j,b in enumerate(coeff))==polynomials(l+z*(h-l))[i]
        return coeff
    for i in range(3):
        cols=[b for j in range(11) for b in bernstein(i,Q(j,100),Q(j+1,100))]
        assert min(cols)>0 and len(cols)==55
        result['min_bernstein_'+str(i)]=str(min(cols))
    assert min(Q('.88975')+Q('1.125')*Q('.11'),Q('.895775')+Q('.95')*Q('.11'))>1

    # Uniform y certificate. Exact determinant and squared moment from
    # the unnormalized signed 4-column Hermitian matrix.
    A,B0,V,h=Q(243,134),Q(147,134),Q(12,134),Q(2,25)
    c2=(1-h)*(1-h/B0)
    assert 0<c2<1 and 0<h<V<A<1+B0-h
    assert A+B0+V==3 and 9-7-2==0 and 9**2+7**2+2**2==134
    C=(5-(A*A+B0*B0+V*V+2*B0*c2)/3)/2
    det=A*B0*V*(1-c2)
    e=(h+V)/4
    # For tr(W)=0 two positive roots sum to P, two negative roots sum to -P.
    # (P^2-C)^2 >= 4 det. A separate lower rational comparison avoids
    # evaluating the nested radical at the critical step.
    pmin=Q('.8318388')
    assert 0<(4*pmin-2)**2-C and ((4*pmin-2)**2-C)**2<4*det
    p=(2+rt(C+2*rt(det)))/4
    y=Q('.021')
    floor=Q('.95')
    assert y<e
    w=1+8*y*(1-y)
    assert 4*(1-2*y)**2>floor**2*3*w
    cap=(1+rt(w/3))/2
    assert pmin-floor*e>Q('.79157') and cap-floor*y<'.79156137'
    result['witness_e']=str(e)
    result['witness_p_lower']=p.enclose()
    result['secant_gap']=(p-floor*e-cap+floor*y).enclose()
    for slope,bar in [(floor,Q('.895775')),(Q('1.125'),Q('.88975'))]:
        assert (1+pmin-slope*e)/2>bar
        result['support_slack_'+str(slope)]=((1+p-slope*e)/2-bar).enclose()
    assert (1+(B(1)/2+rt(5)/8))/2>'.88975'
    return result

def plane():
    # Verify scalar costs in the variance/Gram argument. Pair differences give
    # V(U) <= 2 Z V(sqrt U). The quadratic completion costs 57/(4-3 Z).
    qmax=Q(1,200)
    threshold=(1-rt(8)/3)
    assert rt(8)/3>Q(11,12) and 4-3*(3-rt(8))>rt(12)
    assert 2+2*rt(3)*qmax+5*rt(Q(2,3))<rt(38)
    alpha=Q('6.5')+(Q(57)/(4-3*(1+6*qmax))-7)*qmax
    kappa=B('.5')+alpha/(3*rt(5))
    assert alpha<Q('6.79') and kappa<'1.52'
    assert B('.5')+Q('6.79')/(3*rt(5))<'1.52'
    assert 2*rt(qmax/(3*(1-4*qmax)))<rt(Q(1,3))
    correction=4*rt(threshold)/(1+rt(1-4*qmax))
    assert correction<'.5'
    return dict(squared_bias_coefficient=str(alpha),success_coefficient=kappa.enclose(),
                loss_correction=correction.enclose())

def J(x):
    z=x*rt(2-x*x)
    return B('.5')+rt(16-(1-3*z)**2)/(8*rt(3))

def tangent(gamma,x,h):
    # Differentiate R(z)=1/2+sqrt(16-(1-3z)^2)/(8sqrt(3)).
    x,h=B(x),B(h)
    assert x>0 and x<rt(1-rt(8)/3) and h>0
    z=x*rt(2-x*x)
    g=rt(3)*(1-3*z)*(1-x*x)/(4*rt(16-(1-3*z)**2)*rt(2-x*x))
    # dR/dz = sqrt(3)(1-3z)/(8 sqrt(16-(1-3z)^2))
    if gamma is None: return g
    a=J(x)-g*x+g*g/(4*B(gamma))+g*h/rt(3)
    b=B('1.52')+g*(B('.5')+1/(rt(3)*h))
    splice=a+b/200-(B('.5')+rt(3)/6+(1+rt(3))/400)
    assert g>0 and a<'.875' and b>Q(13,8) and splice>0
    return a,b,splice
def cyclic(m,t,z):
    # Alternative to the paper's secular-root equation: solve the cubic
    # of the traceless signed matrix directly, using exact integer comparisons.
    e=m/t
    C=4*e
    A=(3-C)*(1+z)/2
    B0=3-A-C
    assert A>B0>1>C>0
    sig=(5-(A*A+B0*B0+C*C+2*B0)/3)/2
    det=A*C*(B0-Q(1,3))
    assert sig>0 and det>0
    def poly(u):return u**3-sig*u-det
    l,r=Q(0),Q(3)
    assert poly(l)<0<poly(r)
    for _ in range(115):
        mid=(l+r)/2
        if poly(mid)>0: r=mid
        else: l=mid
    p=1-t+t*(2+B(l,r))/4
    L=t*(rt(A+B0-2*rt(A*B0))-rt(C))**2/3
    return p,L

ROWS="""25 558 816 824 .15361 .09789620
50 502 739 754 .15540 .10124571
100 418 621 650 .158 .10597570
200 289 436 493 .16140 .11265058
300 181 279 366 .16405 .11776132
400 85 138 253 .16625 .12206121
500 0 6 151 .16817 .12584400
660 0 0 0 .17087 .13116868"""

def separation():
    rates=[]
    p0,L0,T0=Q('.78594'),Q('.004'),Q('.78514')
    for line in ROWS.splitlines():
        mppm,lo,up,poss,zs,zp=map(Q,line.split())
        m=mppm/10**6
        lo,up,poss=[k/10**5 for k in (lo,up,poss)]
        p,L=cyclic(m,1-lo,zs)
        single=p-L/5-T0
        assert single>0
        assert p-L/5-(p-Q(1,2))<T0
        p2,L2=cyclic(m,1-poss,zp)
        assert p2>p0 and L2<L0
        d=dict(ppm=int(mppm),score_excess=single.enclose(),
               pair_success_slack=(p2-p0).enclose(),pair_loss_slack=(L0-L2).enclose())
        if up:
            assert 0<=lo<=up<poss
            t=1-up
            y=m/t
            ell=rt(L0/t)
            x=ell+y/2+2*rt(y/3)
            g=tangent(None,x,rt(y))/(2*ell)
            a,b,splice=tangent(g,x,rt(y))
            roof=up+t*a+b*m+L0*g
            assert roof<p0
            assert abs(roof-(up+t*J(x)+Q('1.52')*m))<'1e-32'
            d.update(pair_exclusion_slack=(p0-roof).enclose(),splice=splice.enclose())
        rates.append(d)
    a,b,splice=tangent('.386','.08658','.02')
    assert a<'.782914' and b<'2.954'
    a,b,g=map(Q,('.782914','2.954','.386'))
    assert J(B('.1058'))-Q('.1058')**2/5>'.78367'
    assert Q('.0068')+Q('.9932')*Q('.78367')>T0
    ends=[p0-(a+b*m+(1-a)*(Q('.00682')-Q('13.6')*m)+g*L0) for m in [Q(0),Q('.0005')]]
    assert min(ends)>0
    p,L=cyclic(Q('.00066'),Q(1),Q('.13116'))
    assert p>p0 and L<L0
    return dict(rows=rates,strip_slacks=list(map(str,ends)),strip_splice=splice.enclose())

def distribution(logs,law,n):
    mean=expect(law,logs)
    centered=[abs(x-mean) for x in logs]
    var=expect(law,[x*x for x in centered])
    third=expect(law,[x*x*x for x in centered])
    sigma=rt(n*var)
    error=third/(2*var*sigma)
    return n*mean,sigma,error

def witnesses():
    # Two explicit attacks. q denotes the smallest mean eigenvalue,
    # not a claim about the optimum of the supporting value.
    out=[]
    for tag,t,r,b0 in [('four','.044','.95','.89527837'),
                       ('triple','.028735','1.125','.88884558'),
                       ('triple','.011811','1.625','.87926584'),
                       ('triple','0','6','.87499999')]:
        q,b=Q(t),Q(r)
        if tag=='four':
            a=(1-q)/3
            u=q-a
            p=Q(1,2)+a+rt(q*a)
        else:
            u=2*q-Q(1,2)
            p=Q(3,4)+(rt(4+4*u-7*u*u)-u)/8
            assert (1+2*u)/4==q
        assert Q(-1,2)<=u<=0 and 0<=q<=Q(1,4)
        assert p-b*q>b0
        out.append(dict(family=tag,q=t,b=r,intercept=(p-b*q).enclose()))
    # At 13/8, convexity interpolates the earlier 9/8 and 6 certificates.
    e=(Q(13,8)-Q(9,8))/(6-Q(9,8))
    roof=(1-e)*Q('.88975')+e*Q(7,8)
    assert roof<Q('.888238')
    return dict(attainable=out,interpolated_cap_13_8=B(roof).enclose())

def anglepi():
    # Machin's formula: pi=16 arctan(1/5)-4 arctan(1/239).
    def at(n):
        z=Q(1,n)
        lo=sum((-1)**j*z**(2*j+1)/(2*j+1) for j in range(32))
        return B(lo,lo+z**65/65)
    return 16*at(5)-4*at(239)

def expneg(r):
    # 0 < exp(-r) via odd/even alternating bounds at r/128, then square 7 times.
    assert 0<r<128
    x=r/128
    v=Q(1)
    total=v
    for j in range(1,30):
        v*= -x/j
        total+=v
    return B(total,total-v*x/30)**128

def statistics(key):
    d=design(key)
    if key.startswith('orig'):
        x='.075'
        # Directly verify the less sharp original line used for the baseline designs.
        g=tangent(None,x,'.01')
        a=J(B(x))-g*B(x)+g*g/Q('1.6')+g*Q('.01')/rt(3)
        b=3+4*g+g*100/rt(3)
    else:
        x,h=('.075','.0068') if d.d==3 else ('.078','.0119')
        a,b,_=tangent('.4',x,h)
    assert a<d.a and b<d.b
    # New case prices: the d=3 rank-three layer and uniform d=8 rank-four cost.
    if key.startswith('new') or key=='audit3':
        if d.d==3:assert d.b>=6 and d.a+d.c==Q(7,8)
        else:assert d.a+d.c*Q(2,6)==1 and (1+d.a)/2>Q('.88975')
    g=d.gains
    mat=[B(p)/rt(f) for p,f in zip(d.law,g)]
    K=sum(mat)
    tilted=[v/K for v in mat]
    logs=[logsmall(f) for f in g]
    assert min(g)>0 and K<1
    out=dict(A=str(d.A),B=str(d.B),C=str(d.C),minimum_factor=str(min(g)),K=K.enclose(),
       a_rounding_slack=(d.a-a).enclose(),b_rounding_slack=(d.b-b).enclose(),grid=[])
    hs={'orig3':(18000000,16200000,15300000),'orig8':(40000000,36000000,34000000),
        'new3':(13000000,14500000),'new8':(20000000,21500000),'audit3':(23000000,)}
    pi=anglepi()
    for n in hs[key]:
        # Direct interval exponentiation instead of an exponential majorant.
        moment=rt(100000)*K**n
        _,sig,delta=distribution(logs,tilted,n)
        be=moment*(2/(sig*rt(2*pi))+2*delta)
        frac=moment*(2*rt(3)/(sig*rt(2*pi))+2*delta)
        # Include the slightly looser constants used in the submitted table.
        aux=rt(100000)*expneg(n*(1-Q(K.h,S)))
        bel=aux*(2/(sig*rt('6.28'))+2*delta)
        frl=aux*(2*rt(3)/(sig*rt('6.28'))+2*delta)
        if key.startswith("orig"):
            goal=Q('.006911') if d.d==3 else Q('.009636')
            if n==d.N: assert aux<goal
            if 10*n==9*d.N: assert frl<goal
            if 20*n==17*d.N: assert bel<goal
        elif key=='audit3':
            assert aux<'.00510' and min(g)>Q('.554')
        elif d.N==n:
            assert frl<('.00473' if d.d==3 else '.00539')
            assert bel<('.00277' if d.d==3 else '.00314')
        else:
            assert aux<('.00550' if d.d==3 else '.00942')
        out['grid'].append(dict(N=n,Markov=moment.enclose(),endpoint=be.enclose(),
                    fractional=frac.enclose(),published_conservative=frl.enclose()))
    if key.startswith('orig'):
        n=d.N*3//5
        m,s,err=distribution(logs,d.law,n)
        barrier=logthreshold()
        assert barrier>'11.51' and m-2*s<barrier-Q('2.6') and err<'.0023'
        # Normal left tail lower via Mills ratio. Recrossing via inverse second moment.
        tail=Q(2,5)*expneg(Q(2))/rt(2*pi)
        M=sum(r/(f*f) for r,f in zip(d.law,d.gains))
        fall=expneg(Q('5.2'))*(B(max(1,M))**n)
        slack=tail-err-fall
        assert tail>'.0215' and fall<'.0061' and slack>'.0131'
        out['lower_at_60pct']=dict(N=n,margin=(barrier-Q('2.6')-m+2*s).enclose(),
           BE=err.enclose(),fall=fall.enclose(),lower=slack.enclose())
    return out

def attacks():
    # Marginal leakage per trial does not imply conditional leakage control.
    # A shared persistent switch chooses the high branch with prob 1/50000.
    # Inside it, mix a perfect-monitor trine+orthogonal tuple (prob 1/5)
    # and the planar equatorial strategy for the other 4/5. All L=m=v=0.
    # The lower performance bound p>=.7986 suffices by monotonicity.
    p=Q(4,5)*(B('.5')+rt(5)/8)+Q(1,5)*Q(7,8)
    assert p>'.7986' and Q(1,50000)*Q(1,5)*Q(1,4)==Q('1e-6')
    def bad_rate(d,mu):
        r=[d.lam[j]*v for j,w in enumerate(mu) for v in (1-w,w)]
        assert sum(r)==1
        K=sum(B(a)/rt(f) for a,f in zip(r,d.gains))
        assert K<'.99999'
        # Bound after just one million trials to avoid insignificant underflow.
        missed=rt(100000)*K**1000000
        assert missed<'.01'
        return dict(K=K.enclose(),miss_at_million=missed.enclose(32))
    mark=bad_rate(design('new3'),[Q('.2014'),0,0,0])
    # If a basis-only calibration is substituted for operator domination,
    # I - |w><w| on five exterior modes misses their uniform superposition.
    audit=bad_rate(design('audit3'),[Q(1,8),0,0,0,0,0])
    return dict(shared_switch=mark,basis_only=audit)

if __name__=="__main__":
    checks=dict(rank_witnesses=witnesses(),ranks=ranks(),plane=plane(),rates=separation(),
        evidence={k:statistics(k) for k in ['orig3','orig8','new3','new8','audit3']},
        attacks=attacks())
    print(json.dumps(checks,indent=2))

