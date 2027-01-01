"""Exact finite identities for the two site bounds. No estimates by sampling."""
from itertools import product
import sympy as s


i = s.I
I2, I3, I4 = [s.eye(n) for n in (2,3,4)]
x, y, z = s.Matrix([[0,1],[1,0]]), s.Matrix([[0,-i],[i,0]]), s.diag(1,-1)
tensor = s.kronecker_product
gamma = [tensor(x,I2), tensor(y,I2), tensor(z,x), tensor(z,y)]
chir = tensor(z,z)
axes = range(4)


def zero(a):
    assert all(s.expand(t) == 0 for t in a)


def line():
    # In a quaternion frame. The rotated Gram is diagonal.
    a, b, c = s.symbols("a b c", positive=True)
    U = [a*I2,b*i*x,c*i*y]
    Y = [s.Matrix(t) for t in zip(*[iter(s.symbols("y:6"))]*2)]
    def cross(j,k):
        return U[j].H*Y[k]-U[k].H*Y[j]
    C = (U[1].H*U[0]*U[2].H-U[2].H*U[0]*U[1].H)/a**2
    zero(C.H*C-4*(b*c/a)**2*I2)
    zero(cross(1,2)-C*Y[0]-(U[1].H*U[0]*cross(0,2)-U[2].H*U[0]*cross(0,1))/a**2)
    obs = s.Matrix.vstack(cross(0,1),cross(0,2),cross(1,2))
    mat = obs.jacobian(s.Matrix.vstack(*Y))
    assert s.factor(mat.det()) == 4*a**2*b**2*c**2
    assert mat.subs(c,0).rank()==4 and mat.subs({b:0,c:0}).rank()==4
    return 3


def shifts():
    # Signed unitary transport in real adjoint coordinates.
    rot = s.Matrix([[s.Rational(3,5),-s.Rational(4,5),0],
                    [s.Rational(4,5),s.Rational(3,5),0],[0,0,1]])
    ts = [rot[u,u] for u in ([0,1,2],[2,0,1],[1,2,0])]+[rot.T]
    assert ts[0]*ts[1]!=ts[1]*ts[0]
    E = s.eye(12)
    gs = [tensor(g,I3) for g in gamma]
    C = tensor(chir,I3)
    tested=0
    for signs in product((-1,1),repeat=4):
        T=[tensor(I4,u*sgn) for u,sgn in zip(ts,signs)]
        L=[E-(t+t.H)/2 for t in T]
        b=[(t-t.H)/2 for t in T]
        B=sum(L,-E)+sum((g*d for g,d in zip(gs,b)),s.zeros(12))
        for chi in (1,-1):
            M=(E-chi*C)/2
            P=E-M
            contract=sum((g*(-d*P+g*(2*E-l)*M)
                          for g,l,d in zip(gs,L,b)),s.zeros(12))
            # (H0+chi Gamma)g = chi Gamma v_chi gives M v_chi = -M(H0+chi Gamma)g.
            zero(contract+M*(B+chi*C)-6*M)
            tested+=1
    return tested


def currents():
    # Independent row jets at the center and its transported neighbors.
    # Three rows over colors and two spins in a common Weyl basis.
    U,Up,Um,G,Gp,Gm,V,Vp,Vm = [
        s.Matrix(6,1,s.symbols(name+":6", real=True))
        for name in ("u","p","m","g","f","d","v","a","b")]
    A=tensor(s.Matrix([[0,0,0],[0,0,-1],[0,1,0]]),I2)
    count=0
    for chi in (1,-1):
        p=[j for j in axes if chir[j,j]==chi]
        m=[j for j in axes if chir[j,j]==-chi]
        for g in gamma:
            c=tensor(I3,g[p,m])
            out=(U.H*A*(-Gp+c*Vp)+Up.H*A*(G+c*V))/2
            inc=(Um.H*A*(-G+c*V)+U.H*A*(Gm+c*Vm))/2
            Y=-(Gp-Gm)/2+c*(V+(Vp+Vm)/2)
            zero(out+inc-U.H*A*Y-((Up-Um)/2).H*A*G+(U-(Up+Um)/2).H*A*c*V)
            count+=1
    return count


def compress():
    B=s.Matrix([[1,0,0],[0,1,0]])
    gs=[s.Matrix([[1,j,-1],[j,-2,0],[0,1,-1]]) for j in (0,1,2)]
    ks=[]
    for g in gs:
        A=I3+g.H*g
        K=B*A.inv()*B.H
        X=A.inv()*B.H*K.inv()
        zero(B*X-I2)
        zero(X.H*A*X-K.inv())
        ks.append(K)
    assert ks[0]*ks[1]!=ks[1]*ks[0]
    K=3*sum((k.inv() for k in ks),s.zeros(2)).inv()
    for j in (0,1):
        # Sharp diagonal comparison before multiplying by any F0.
        assert K[j,j] <= 3/sum(1/k[j,j] for k in ks)
    return len(ks)


if __name__ == "__main__":
    print("site screening, exact line / contraction / incident sums / compression",
          line(), shifts(), currents(), compress())
