"""Scalar identities behind the binary ceiling, zero-cost comparison and prices."""
from fractions import Fraction as Q
from itertools import product
import json
from checks import I, J, root


def ceiling_identities():
    # Check polynomial identities by interpolation. Each variable has degree
    # at most four. Five distinct values per variable suffice. No positivity
    # claim depends on a finite grid of physically sampled states.
    for q, a, b, v in product(range(5), repeat=4):
        s, d = 1 - q, 1 - 2*q
        parseval = q*(s*s + v - a*a) + s*(q*q + v - b*b) + 2*s*q*(2*v + 4*(s*q-v))
        assert parseval == s*q*(1+8*s*q) + d*d*v - q*a*a - s*b*b
        # In the product of slacks the mean linear term vanishes.
        avg_product = (q*a+s*b)**2 - 4*a*a*b*b - (d*d-(a-b)**2)*v
        assert q*a*a + s*b*b - d*d*v == avg_product + 4*a*a*b*b + (a-b)**2*(s*q-v)
        x = v
        for k in (1, -1):
            slack = k*(2*(s+k*a)*(q+k*b) - (s+k*a)*(q+x) - (q+k*b)*(s-x))
            assert slack == q*a + s*b + k*2*a*b - k*(d+k*(a-b))*x


def zero_cost(gamma):
    # J is the latitude success R after z = u sqrt(2-u^2).
    # Bracket the derivative zero of the strictly concave objective.
    left, right = Q(0), Q(".23")
    assert right < root(1-root(8)/3)
    derivative = lambda u: J(I(u))[1] - 2*gamma*u
    assert derivative(left) > 0 and derivative(right) < 0
    for _ in range(65):
        mid = (left + right)/2
        if derivative(mid) > 0:
            left = mid
        else:
            assert derivative(mid) < 0
            right = mid
    u = I(left)
    z = u*root(2-u*u)
    value = J(u)[0] - gamma*u*u
    # Direct substitution into the formula in terms of z.
    via_z = (1 + root((1-(1-3*z)**2/16)/3))/2 - gamma*(1-root(1-z*z))
    assert max(value.lo, via_z.lo) <= min(value.hi, via_z.hi)
    upper = value + derivative(left)*(right-left)
    assert upper.hi - value.lo < Q("1e-30")
    return dict(u=float(left), z=z.out(), score=value.out()), value.lo, upper.hi


def run():
    ceiling_identities()
    latitude, binary = I(".5")+root(5)/8, I(".5")+root(3)/6
    assert latitude > ".7795" and (1+latitude)/2 > ".88975"
    assert latitude < binary and binary < Q(7, 8)
    # The two shallower bounds control the third rank between the slopes.
    w = (Q(13,8)-Q(9,8))/(6-Q(9,8))
    at_13_8 = (1-w)*Q(".88975") + w*Q(7,8)
    assert Q(".888237") < at_13_8 < Q(".888238")
    out = dict(latitude_zero=latitude.out(), binary_zero=binary.out(),
               rank3_cap_at_13_8=str(at_13_8))
    for g in (Q(1,5), Q(2,5)):
        item, lo, hi = zero_cost(g)
        if g == Q(1,5):
            assert Q(".78367054121") < lo < hi < Q(".78367054122")
        assert latitude < lo and binary > hi
        # With D=2 a kink appears for priors 1:4 and vanishes for 1:1.
        threshold = Q(1,8)/(Q(7,8)-lo)
        assert 1 < threshold <= Q(1,8)/(Q(7,8)-hi) < 4
        item["prior_ratio_threshold"] = float(threshold)
        out[str(g)] = item
    return out


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))
