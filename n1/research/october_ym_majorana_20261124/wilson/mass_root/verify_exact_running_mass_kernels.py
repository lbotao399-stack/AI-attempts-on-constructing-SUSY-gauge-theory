"""Direct exact thermal Wilson matrices for the two circular colors at N=3."""
import sympy as sp


def verify():
    one = sp.eye(2)
    sx = sp.Matrix([[0,1],[1,0]])
    sy = sp.Matrix([[0,-sp.I],[sp.I,0]])
    sz = sp.diag(1,-1)
    gamma = [sp.kronecker_product(sx, t) for t in (sx,sy,sz)] + [sp.kronecker_product(sy,one)]
    eye = sp.eye(3)
    J = [sp.Matrix([[0,0,0],[0,0,-1],[0,1,0]]),
         sp.Matrix([[0,0,1],[0,0,0],[-1,0,0]]),
         sp.Matrix([[0,-1,0],[1,0,0],[0,0,0]])]
    delta = sp.Rational(1,8192)
    cosine = 1-delta
    sine = sp.sqrt(1-cosine**2)
    rotation = lambda j,c,s:eye+s*J[j]+(1-c)*(J[j]**2)
    temporal = rotation(2,sp.Rational(1,2),sp.sqrt(3)/2)
    for sign in (1,-1):
        phase=(1+sign*sp.I*sp.sqrt(3))/2
        shifts=[phase*temporal, rotation(0,cosine,sine), rotation(1,cosine,sine), eye]
        H=sum((eye-(a+a.H)/2 for a in shifts), sp.zeros(3))
        A=sum((sp.kronecker_product(g,(a-a.H)/2) for g,a in zip(gamma,shifts)),sp.zeros(12))
        D=sp.kronecker_product(sp.eye(4),H-delta*eye)+A
        spin=gamma[1]*gamma[2]-sign*sp.I*sp.eye(4)
        polar=spin.nullspace()
        assert len(polar)==2
        for row in polar:
            state=sp.kronecker_product(row,sp.Matrix([1,sign*sp.I,0]))
            assert (D*state).applyfunc(sp.simplify)==sp.zeros(12,1)
            assert (D.H*state).applyfunc(sp.simplify)==sp.zeros(12,1)
    print('PASS: original 12-component thermal Wilson operator and adjoint have four exact charged null vectors.')


if __name__ == '__main__':
    verify()
