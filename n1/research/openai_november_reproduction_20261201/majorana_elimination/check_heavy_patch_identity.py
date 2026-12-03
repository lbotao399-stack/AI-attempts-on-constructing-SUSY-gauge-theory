"""Exact checks for the coarse partition, flat patch ground mode and signed Schur orientation."""
import sympy as sp


def pfaffian(a):
    if not a.rows:
        return sp.S.One
    return sum((-1)**(j+1)*a[0,j]*pfaffian(a.minor_submatrix(0,0).minor_submatrix(j-1,j-1))
               for j in range(1,a.rows) if a[0,j])


def check_partition():
    c,m=sp.symbols('c m')
    local=c*(4+m)-4
    assert sp.expand(local**2+8*(1+local)*(1-c)+12*(1-c)**2-4*(1-c**2)-c**2*m**2)==0
    assert sp.expand(2*(1+local)+6*(1-c)-2*c*(1+m))==0
    for ell in (2,3,4):
        # Three intervals exercise a seam and ensure their two neighbors are distinct.
        n=3*ell
        angle=sp.pi/(2*ell)
        weights=[]
        for x in range(n):
            k,j=divmod(x,ell)
            w=sp.zeros(3,1)
            w[k]=sp.cos(angle*j);w[(k+1)%3]=sp.sin(angle*j)
            weights.append(w)
        for x,w in enumerate(weights):
            assert sp.trigsimp(w.dot(w)-1)==0
            assert sp.simplify(sp.expand_trig(w.dot(weights[(x+1)%n])-sp.cos(angle)))==0
            assert sp.simplify(sp.expand_trig(w.dot(weights[(x-1)%n])-sp.cos(angle)))==0
    assert sp.Rational(17,8)-sp.Rational(33,16)==sp.Rational(1,16)


def check_mixed_intervals():
    lengths=(2,3,2)
    weights=[]
    edge_cosines=[]
    for i,length in enumerate(lengths):
        angle=sp.pi/(2*length)
        for j in range(length):
            w=sp.zeros(len(lengths),1)
            w[i]=sp.cos(j*angle)
            w[(i+1)%len(lengths)]=sp.sin(j*angle)
            weights.append(w)
            edge_cosines.append(sp.cos(angle))
    for i,w in enumerate(weights):
        nxt=(i+1)%len(weights)
        assert sp.simplify(w.dot(w)-1)==0
        assert sp.simplify(w.dot(weights[nxt])-edge_cosines[i])==0
        for k in range(len(lengths)):
            if w[k]!=0:
                avg=(weights[i-1][k]/edge_cosines[i-1]+weights[nxt][k]/edge_cosines[i])/2
                assert sp.simplify(avg-w[k])==0


def check_half_turn_trial():
    # Two open sites per axis. All 16 interior weights are equal.
    from itertools import product
    from collections import defaultdict
    i=sp.I
    x=sp.Matrix([[0,1],[1,0]])
    y=sp.Matrix([[0,-i],[i,0]])
    z=sp.diag(1,-1)
    gamma=[sp.kronecker_product(z,sp.eye(2))]+[
        sp.kronecker_product(x,g) for g in (x,y,z)]
    root=sp.sqrt(7)/4
    r1=sp.Matrix([[sp.Rational(3,4),root,0],[root,-sp.Rational(3,4),0],[0,0,-1]])
    r2=z.row_join(sp.zeros(2,1)).col_join(sp.Matrix([[0,0,1]]))
    r2=r2*r1*r2
    color=sp.Matrix([1,0,0])
    assert r1*r1==r2*r2==sp.eye(3) and (r1+r2)*color==3*color/2
    assert r1*r2!=r2*r1
    # Columns are the four arbitrary spin inputs. Sum over the full output halo.
    out=defaultdict(lambda:sp.zeros(12,4))
    source=sp.kronecker_product(sp.eye(4),color)
    for pos in product(range(2),repeat=4):
        out[pos]+=7*source/2
        for mu,rotation in enumerate([sp.eye(3),r1,r2,sp.eye(3)]):
            for sign in (-1,1):
                target=list(pos);target[mu]+=sign
                out[tuple(target)]-=sp.kronecker_product((sp.eye(4)+sign*gamma[mu])/2,rotation*color)
    square=sum((v.H*v for v in out.values()),sp.zeros(4))
    c=sp.Rational(1,2)
    assert square.applyfunc(sp.simplify)==16*((sp.Rational(7,2)*(1-c))**2+4*(1-c**2))*sp.eye(4)


def check_pfaffians():
    j=sp.Matrix([[0,1],[-1,0]])
    regular=sp.diag(j,2*j)
    frame=sp.Matrix([[1,0],[0,1],[0,0],[0,0]])
    columns=sp.Matrix([[1,0],[0,1],[1,2],[0,1]])
    for scale in (1,2,sp.I):
        k=-(scale*j).inv()
        a=regular-frame*scale*j*frame.T
        for l in (sp.zeros(4,0),columns,sp.eye(4)):
            bordered=a.row_join(l).col_join((-l.T).row_join(sp.zeros(l.cols)))
            rhs=sp.diag(k,sp.zeros(l.cols))
            joined=frame.row_join(l)
            rhs+=joined.T*regular.inv()*joined
            assert sp.simplify(pfaffian(bordered)*pfaffian(k)-pfaffian(regular)*pfaffian(rhs))==0


if __name__=='__main__':
    check_partition()
    check_mixed_intervals()
    check_half_turn_trial()
    check_pfaffians()
    print('Exact cyclic weights at spacings 2, 3 and 4; flat shifted-mass polynomial; '
          'mixed-interval recurrences, four-spin half-turn Gram matrix, nine oriented source-border identities, including a physical zero.')
