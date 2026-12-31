"""Revised scalar checks. Python 3.12+.
Run python verify_new.py to write new_ranges.csv and power_bounds.json in the current directory.
Use assertions. Floating point values are displays only.
"""
from checks import F,I,Interval,root,J,cyclic,exp_minus_upper,design
p0,L0,T0=F('.78594'),F('.004'),F('.78514')
def lower(M,theta,pair,z=None):
    # Mix the cyclic strategy and perfect play. Spend the entire alarm budget.
    t=1-theta
    e=M/t
    if pair:
        # Round z down to keep the total loss within L0. Floor is exact.
        u=(root(3*L0/t)+root(4*e))/root(3-4*e)
        z=F(((u*root(2-u*u)).lo*10**8).__floor__(),10**8)
    p,L,T=cyclic(e,z,'.2')
    if pair:
        assert t*L < L0 and theta+t*p > p0
        return (theta+t*p).out(),(t*L).out(),float(z)
    assert theta+t*T>T0
    return (theta+t*T).out()


from pathlib import Path
import json,csv
H=Path.cwd()
def sq(x): return x*x
def quartics():
    u,k=F('.31'),33
    def P(x):return (u+k*x*x)*(1-8*x-8*x*x-96*u/k)+216*u*x*x
    def Q(x,a,b):
        return (u+k*x*x)*(3*a+6*b*x-4*u-k*x*x-(1-x)**2/(3*u))-3*x*(1-x)
    # Exact expansion by finite differences. Quartic leading coefficient <0.
    for t,a,b,c,lo,der,low in [
        ('P','0','0','.02','.0057','.097','23'),
        ('Q1','.7795','1.125','.03','.00087','.023','7'),
        ('Q2','.79155','.95','.04','.00049','.059','9.72')]:
        a,b,c,lo,der,low=map(F,[a,b,c,lo,der,low])
        f=P if t=='P' else lambda x:Q(x,a,b)
        if t!='P':assert (1+a)/2+b*F('.11')>1
        d=(8*(f(c+1)-f(c-1))-f(c+2)+f(c-2))/12
        a4=(f(c+2)-4*f(c+1)+6*f(c)-4*f(c-1)+f(c-2))/24
        assert a4<0
        R=lambda x:(f(x)-f(c)-d*(x-c))/(x-c)**2
        rem=min(R(0),R(F('.11')))
        assert f(c)>lo and abs(d)<der and rem>low and der**2<4*lo*low
        print(t,*map(float,(f(c),d,rem)))
    A,B,V,h=F(243,134),F(147,134),F(12,134),F('.08')
    c2=(B-h)*(1-h)/B
    C=F(5,2)-(A*A+B*B+V*V)/6-B*c2/3
    det=A*B*V*(1-c2)
    p=I('.5')+root(C+2*root(det))/4
    e=(V+h)/4
    assert A>V>h>0 and B+1-h>A and 0<c2<1 and p>'.8318388'
    assert p-F('.95')*e>'.79157' and p-F('1.125')*e>'.7795'
    y=F('.021')
    S=1+8*y*(1-y)
    gap=(1+root(S/3))/2-F('.95')*y
    assert y<e and gap<'.79156137' and 4*(1-2*y)**2>3*F('.95')**2*S
    print('zero loss witness, e, lower p, secant, ceiling minus .95y',
          float(e),p.out(),(p-F('.95')*e).out(),gap.out())
    # Qutrit compression slope 6.
    for m in [2,3]:
        assert I('.5')+root(F(2,3)*(8-F(2*m,3)))/6 < F(7,8)-F(m,90)
    r=F('.3')
    p1=F(1,2)+(F(2,3)+F(22,3)*r*r-((1-2*r)/3)**2)/(12*r)
    assert p1<F(7,8)-F(1,90)
    print('one zero middle eigenvalue',float(p1))

def plane_constants():
    assert 2+2*root(3)*F('.005')+5*root(F(2,3))<root(38)
    assert F(3,8)/(1-F(3,4)*F('1.03'))<F(5,3)
    assert F('6.5')+(F(190,3)-7)*F('.005')<F('6.79')
    assert I('.5')+F('6.79')/(3*root(5))<F('1.52')
    top=root(1-root(8)/3)
    assert 4*top/(1+root('.98'))<'.5'
    assert 2*root(F('.005')/(3*F('.98')))<1/root(3)
    # Cyclic secant with a narrow rounding margin.
    p,L,T=cyclic('.000784','.173','.2')
    diff=T-F(13,8)*F('.000784')-F('.784368')
    assert diff>'1.0914e-8' and diff<'1.0915e-8'
    print('cyclic secant margin',diff.out())
def line(g,u,h):
    g,u,h=map(I,[g,u,h])
    J0,r=J(u)
    a=J0-r*u+r*r/(4*g)+r*h/root(3)
    b=I('1.52')+r/2+r/(h*root(3))
    assert r>0 and g>0 and h>0 and u>0 and u<root(1-root(8)/3)
    assert a<'.875' and b>F(13,8)
    assert a+b*F('.005')>I('.5')+root(3)/6+(I('.5')+root(3)/2)*F('.005')
    return a,b
def outer(M,th):
    t=1-th
    y=M/t
    ell=root(F('.004')/t)
    s=ell+y/2+2*root(y/3)
    g=J(s)[1]/(2*ell)
    a,b=line(g,s,root(y))
    return th+t*a+b*M+g*F('.004')
def ranges():
    rows=[['m','score_possible_from','pair_excluded_through','pair_possible_from',
           'z_score','T_score','upper_p','z_pair','witness_p','witness_L']]
    for m,l,u,v,z in [
        ('.000025','.00558','.00816','.00824','.15361'),
        ('.000050','.00502','.00739','.00754','.15540'),
        ('.000100','.00418','.00621','.00650','.158'),
        ('.000200','.00289','.00436','.00493','.16140'),
        ('.000300','.00181','.00279','.00366','.16405'),
        ('.000400','.00085','.00138','.00253','.16625'),
        ('.000500','0','.00006','.00151','.16817'),
        ('.000660','0',None,'0','.17087')]:
        M=F(m)
        upper=None
        if u:
            a=outer(M,F(u))
            assert a<'.78594'
            upper=a.out()
        T=lower(M,F(l),False,z)
        p,L,Z=lower(M,F(v),True)
        rows.append([m,l,u,v,z,T,upper,Z,p,L])
        print(*rows[-1])
    with (H/'new_ranges.csv').open('w',newline='',encoding='utf-8') as f:
        csv.writer(f).writerows(rows)
    # One fixed separating hyperplane certifies a continuous band.
    a,b=line('.386','.08658','.02')
    assert a<'.782914' and b<'2.954'
    assert I('.00680')+I('.99320')*F('.78367')>'.78514'
    u=I('.1058')
    assert J(u)[0]-u*u/5>'.78367'
    for M,th in [('0','.00682'),('.0005','.00002')]:
        cert=F(th)+(1-F(th))*F('.782914')+F('2.954')*F(M)+F('.386')*F('.004')
        assert cert<F('.78594')
        print('strip upper',M,th,float(cert))
    # Sharp comparison with previous .000660 witness.
    p,L,_=cyclic('.00066','.13116','.2')
    assert p>'.78594' and L<'.004'

def fixed(x):
    x=I(x)
    den=10**29
    return Interval(F((den*x.lo).__floor__(),den),F((den*x.hi).__ceil__(),den))
def logval(g):
    x=1-g
    assert abs(x)<F('.21')
    # Natural log at a positive rational. Enclose the absolute remainder.
    t=-sum(x**j/j for j in range(1,37))
    err=abs(x)**37/(37*(1-abs(x)))
    return fixed(Interval(t-err,t+err))
def stats(z,P,N):
    mu=fixed(sum(a*b for a,b in zip(z,P)))
    sqv=fixed(sum(b*(a-mu)**2 for a,b in zip(z,P)))
    sig=root(N*sqv)
    rho=fixed(sum(b*(a-mu).absmax()**3 for a,b in zip(z,P)))
    delta=rho/(2*sqv*sig)
    return N*mu,sig,delta
def power(tag,d,hs):
    if tag=='original':
        x=design(d)
        A,B,C=map(lambda k:F(str(x[k])),('A','B','C'))
        w=[F(1),F('1.6'),B,C]
        lam=list(map(lambda k:F(str(k)),x['branch_probabilities']))
        p=list(map(lambda k:F(str(k)),x['alternative']))
        stake=F(str(x['stake']))
    else:
        if d==3:
            ai,bi=line('.4','.075','.0068')
            a,b=F('.782435'),F('6.028')
            assert b>=6
            c=F(7,8)-a
            g,k=F('.12'),F('.18')
            prob='.79 .10 .098 .012'
            stake=F('.0027')
            p=list(map(F,'.21406 .001 .00005 .003'.split()))
            ep=F('.0001')
        else:
            ai,bi=line('.4','.078','.0119')
            a,b=F('.782595'),F('4.057')
            c=3*(1-a)
            g,k=F('.09'),F('.043')
            prob='.78 .098 .092 .030'
            stake=F('.00215')
            p=list(map(F,'.21406 .001 .0001 .0005'.split()))
            ep=F('.000001')
        assert ai<a and bi<b
        if tag=='audit':
            assert d==3
            g,k=F('.15'),F('.2')
            prob='.60 .07 .08 .012 .22 .018'
            p.extend([F('1e-6'),F('1e-4')])
            stake=F('.0015')
        B,C=b*(1+g),c*(1+k)
        A=a+b*(2+1/g)*F('1e-6')+c*(2+1/k)*ep
        w=[F(1),F('1.6'),B,C]
        if tag=='audit':
            A=a
            w.extend([b*(2+1/g)/F('.8'),c*(2+1/k)/F('.8')])
        lam=list(map(F,prob.split()))
    assert sum(lam)==1 and len(p)==len(w)==len(lam)
    gap=1-A-sum(i*j for i,j in zip(w,p))
    assert gap>0
    r=[];z=[];G=[]
    for pi,mu,wi in zip(lam,p,w):
        for v in [0,1]:
            r.append(pi*(mu if v else 1-mu))
            f=1+stake*(gap+wi*(mu-v)/pi)
            assert f>0
            G.append(f)
            if tag!='audit':
                z.append(logval(f))
    assert sum(r)==1
    un=[fixed(ri/root(f)) for ri,f in zip(r,G)]
    K=fixed(sum(un))
    assert K<1
    q=[fixed(x/K) for x in un]
    print(tag,d,'A B C gap minG K',*[float(x) for x in [A,B,C,gap,min(G)]],K.out())
    if tag=='original':
        N=design(d)['N']*3//5
        mu,sd,err=stats(z,r,N)
        # b=5 log(10)>11.51.
        assert 10*sum(F(9,11)**(2*j+1)/(2*j+1) for j in range(30))>F('11.51')
        assert mu-2*sd<F('11.51')-F('2.6') and err<F('.0023')
        M=sum(a/f**2 for a,f in zip(r,G))
        assert N*max(F(0),M-1)<F('.084') and exp_minus_upper(F('5.116'))<F('.0061')
        # Mills lower bound at 2. exp(2) bounded above by geometric tail.
        import math
        E2=sum(F(2**i,math.factorial(i)) for i in range(20))+F(2**20,math.factorial(20))/(1-F(2,21))
        assert F(2,5)/(E2*root(F(44,7)))>F('.0215')
        print('60pct mean sd delta, N(M-1)',mu.out(),sd.out(),err.out(),float(N*(M-1)))
    info=[]
    for N in hs:
        bound=root(100000)*exp_minus_upper(N*(1-K.hi))
        item=dict(N=N,original_inequality=float(bound.hi))
        if tag!='audit':
            _,sd,err=stats(z,q,N)
            coef=1/(sd*root('6.28'))
            endpoint=bound*(2*coef+2*err)
            general=bound*(2*root(3)*coef+2*err)
            goal=F('.006911') if d==3 else F('.009636')
            if tag=='original':
                assert endpoint<goal
                if 10*N>=9*design(d)['N']:
                    assert general<goal
            else:
                assert general<goal
                if N==13000000:
                    assert general<'.00473' and endpoint<'.00277'
                if N==20000000:
                    assert general<'.00539' and endpoint<'.00314'
                if N==14500000:
                    assert bound<'.00550'
                if N==21500000:
                    assert bound<'.00942'
            item.update(SD=sd.out(),delta=err.out(),endpoints=float(endpoint.hi),general=float(general.hi))
        else:
            assert bound<'.00510' and min(G)>F('.554')
        print(item)
        info.append(item)
    return dict(label=tag,d=d,A=float(A),B=float(B),C=float(C),stake=float(stake),weights=list(map(float,w)),
           branches=list(map(float,lam)),alternative=list(map(float,p)),gap=float(gap),K=K.out(),
           factors=list(map(float,G)),rows=info)

if __name__=='__main__':
    quartics()
    plane_constants()
    ranges()
    data=[power(tag,d,N) for tag,d,N in [
          ('original',3,[18000000,16200000,15300000]),
          ('original',8,[40000000,36000000,34000000]),
          ('revised',3,[13000000,14500000]),
          ('revised',8,[20000000,21500000]),
          ('audit',3,[23000000])]]
    (H/'power_bounds.json').write_text(json.dumps(data,indent=2)+'\n',encoding='utf-8')

