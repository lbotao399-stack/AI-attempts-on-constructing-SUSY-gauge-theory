"""Exact constants, dyadic meshes and a coupled Neumann-box projection fixture."""
from fractions import Fraction
import sympy as sp


def check_mass_bounds():
    d,z,d0=sp.symbols('d z d0')
    # Replace |z| by q*d and d0 by h*d.  The coercivity bound stays valid for
    # 0<=q<=1/4, 0<=h<=1 and 0<=d<=1/2.
    q,h=sp.symbols('q h')
    rhs=d-2*d*q*q+2*(1-d)*(1-q)-h/8
    assert sp.expand(rhs.subs({q:sp.Rational(1,4),h:1})-sp.Rational(5,8)
                     -(sp.Rational(3,4)-5*d/8))==0
    assert sp.Rational(5,8)/70==sp.Rational(1,112)
    assert 2*Fraction(1,448)*112==Fraction(1,2)
    for ell in (1,3,16,129,1024):
        cut=Fraction(1,2*ell**2)
        for width in (Fraction(1,2),Fraction(1,2592)):
            right=min(width,cut)
            pieces=1
            while right<width:
                end=min(width,2*right)
                assert 2*(end-right)*112/(448*max(right,cut))<=Fraction(1,2)
                right=end
                pieces+=1
            assert pieces<=2+(2*ell**2).bit_length()
    # Exponents written in powers of beta for box rank, marked cost and floor.
    for ell,rank,pressure in ((Fraction(1,8),Fraction(1,2),0),
                              (Fraction(3,20),Fraction(3,5),Fraction(1,5))):
        assert 4*ell==rank and 1-4*ell-rank==-pressure


def check_projection():
    # Two neighboring open length-two boxes, one with a nontrivial adjoint link.
    eye=sp.eye(3)
    rotation=sp.Matrix([[0,-1,0],[1,0,0],[0,0,1]])
    edge=eye.row_join(-rotation)
    w1=edge.T*edge/2
    w2=eye.row_join(-eye)
    w2=w2.T*w2/2
    kinetic=sp.diag(w1,w2)
    low=sp.eye(12)-kinetic
    assert low*low==low and low.T==low
    # Mark one endpoint only. The two projections do not commute.
    bad=sp.diag(*([1]*3+[0]*9))
    assert low*bad!=bad*low
    frame=sp.Matrix.hstack(*low.row_join(bad).columnspace())
    retained=frame*(frame.T*frame).inv()*frame.T
    assert retained**2==retained and retained*low==low and retained*bad==bad
    assert (kinetic+retained-sp.eye(12)).is_positive_semidefinite
    assert retained.rank()==9
    bond=sp.zeros(3,12)
    bond[:,3:6]=eye;bond[:,6:9]=-rotation.T
    assert (kinetic+bond.T*bond/2+retained-sp.eye(12)).is_positive_semidefinite


if __name__=='__main__':
    check_mass_bounds()
    check_projection()
    print('Heavy Wilson coercivity constants, both dyadic mass ranges and a noncommuting marked-box span passed.')
