"""Symbolic projection and Wilson Schur vertices for (17)."""
import json
import sympy as s

def check_vertices():
    # In chiral blocks let X = -i b T_{-+}, T^2=m.
    # Check the two vertex products before imposing a=1/(1+m b^2).
    # The gamma matrices and colors are tested separately in check_sheets.
    a,b,m,r = s.symbols("a b m r", real=True)
    I = s.I
    e = s.eye(2)
    z = s.zeros(2)
    # A unitary change of minus basis using T_{-+}/sqrt(m)
    # is a separate chiral frame choice. The two vertices stay arbitrary.
    h = s.symbols("h", positive=True)
    x = -I*b*h*e
    p = (a*e).row_join(-a*x).col_join((a*x).row_join((1-a)*e))
    y = e.col_join(x)
    assert ((p*p-p).subs(a,1/(1+h*h*b*b))).applyfunc(s.cancel) == s.zeros(4)
    assert ((p*y-y).subs(a,1/(1+h*h*b*b))).applyfunc(s.cancel) == s.zeros(4,2)
    u = s.Matrix(2, 2, s.symbols("u:4"))
    v = s.Matrix(2, 2, s.symbols("v:4"))
    # H1 maps the minus constant pair to upper and returns from lower.
    forward = u.col_join(z)
    reverse = z.row_join(-v)
    pp = (s.eye(4)-p)*forward/(1+r)
    pr = reverse*p/(1+r)
    p2 = (reverse*pp-pr*forward)/2
    assert (p2 - v*(a*x/(1+r))*u).applyfunc(s.cancel) == z
    # Use the separately verified p*y=y before computing B_0R.
    b0r = reverse*y/(1+r)
    br0 = pp[:2,:]
    answer = p2 - b0r*br0
    assert (answer - v*x*u*(1+r*a)/(1+r)**2).applyfunc(s.cancel) == z
    return 2

def check_frequency():
    u,r,t = s.symbols("u r t", positive=True)
    for m in [1,2]:
        k = -1 + m*u
        a = (1+k/r)/2
        assert s.cancel((r*r-k*k-m*u*(2-u)).subs(r**2,1+m*(m-1)*u*u)) == 0
        reduced = t/(r+k)*(1+r*a)/(1+r)**2
        half = t*(1+2/(r+k))/(2*(1+r)**2)
        assert s.cancel(reduced-half)==0
        if m==1:
            assert s.cancel(reduced.subs(r,1)-t/(4*u)-t/8)==0
        else:
            B = (1-u/(r+1+u)+u)/(1+r)**2
            num = s.together(reduced - t/(2*u)*B).as_numer_denom()[0]
            assert s.rem(num,r*r-1-2*u*u,r)==0
            w = s.Symbol("w",positive=True)
            z = 1-2*w*w
            subst = {u:2*w/z, r:(1+2*w*w)/z}
            assert s.cancel(B.subs(subst)-z*(1+2*w)/(4*(1+w))) == 0
            diff = (reduced-t/(8*u)).subs(subst)
            assert s.cancel(diff-t*z*(1-2*w-4*w*w)/(16*(1+w))) == 0
            assert (1-2*w-4*w*w).subs(w,s.Rational(1,2)) == -1
    minimum = s.Rational(1,4)-s.Rational(1,8)
    assert minimum == s.Rational(1,8)
    assert 4*2*minimum**2 == s.Rational(1,8)
    Q = s.Rational
    q = Q(4,7)
    assert (q+1/q)/2 == Q(65,56) and (1/q-q)/2 == Q(33,56)
    assert 1-2*Q(33,56)**2 > Q(1,4)
    assert 65*(3+Q(3,2)) < 300
    assert 4*(q**8+q**24)/(1-q**32) < Q(1,20)
    assert Q(19,20)**2/2 == Q(361,800)
    return [1,2]

if __name__=="__main__":
    print(json.dumps(dict(vertex_blocks=check_vertices(), cuts=check_frequency(),
                          m2_correction="1/16", m2_sharper="361/800", quartic_lower=["1","1/8"]),
                     sort_keys=True,separators=(",",":")))
