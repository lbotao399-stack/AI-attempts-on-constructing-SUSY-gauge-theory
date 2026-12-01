"""Exact one-Majorana coherent-transfer check; no floating point."""
import json
import sympy as s
from sympy.physics.matrices import msigma
from sympy.polys.domains import QQ_I
from sympy.polys.matrices import DomainMatrix


def mul(a,b):
    return (DomainMatrix.from_Matrix(a).convert_to(QQ_I)
            .matmul(DomainMatrix.from_Matrix(b).convert_to(QQ_I))).to_Matrix()


def pfaffian(a):
    """Eliminate from the last pair, independently of first-pair code."""
    assert a == -a.T
    a = [[QQ_I.from_sympy(s.expand(x)) for x in row] for row in a.tolist()]
    value = QQ_I.one
    while a:
        n = len(a)
        pivot = next((j for j in range(n-1) if a[j][n-1]), None)
        if pivot is None:
            return s.S.Zero
        if pivot != n-2:
            a[pivot],a[n-2]=a[n-2],a[pivot]
            for row in a:
                row[pivot],row[n-2]=row[n-2],row[pivot]
            value=-value
        p=a[n-2][n-1]
        value*=p
        for i in range(n-2):
            for j in range(i+1,n-2):
                a[i][j] += (a[i][n-1]*a[j][n-2]
                            -a[i][n-2]*a[j][n-1])/p
                a[j][i]=-a[i][j]
        a=[row[:n-2] for row in a[:n-2]]
    return QQ_I.to_sympy(value)


def rotation(w,x,y,z):
    w,x,y,z=map(s.Integer,(w,x,y,z))
    q=w*w+x*x+y*y+z*z
    return s.Matrix([[q-2*y*y-2*z*z,2*(x*y-w*z),2*(x*z+w*y)],
                     [2*(x*y+w*z),q-2*x*x-2*z*z,2*(y*z-w*x)],
                     [2*(x*z-w*y),2*(y*z+w*x),q-2*x*x-2*y*y]])/q


def annihilators(q):
    out=[]
    for i in range(q):
        entries={}
        for col in range(1<<q):
            if col & (1<<i):
                row=col^(1<<i)
                entries[row,col]=(-1)**bin(col & ((1<<i)-1)).count('1')
        out.append(s.SparseMatrix(1<<q,1<<q,entries))
    return out


EPS=s.Matrix([[0,1],[-1,0]])
G0=s.diag(1,1,-1,-1)
GI=[s.BlockMatrix([[s.zeros(2),s.I*msigma(i)],
                   [-s.I*msigma(i),s.zeros(2)]]).as_explicit()
    for i in (1,2,3)]
C=s.BlockMatrix([[s.zeros(2),EPS],[EPS,s.zeros(2)]]).as_explicit()


def slice_data(links,k):
    b=s.eye(3)
    a=s.zeros(6)
    for i,u in enumerate(links):
        b-=k*(u+u.T)
        a+=s.I*k*s.kronecker_product(EPS*msigma(i+1),u-u.T)
    return s.kronecker_product(s.eye(2),b),s.simplify(a)


def fock_density(links,k):
    b,a=slice_data(links,k)
    assert a == -a.T
    assert b == b.H
    assert b.is_diagonal()
    assert all(x>0 for x in b.diagonal())
    ops=annihilators(6)
    exponent=s.zeros(64)
    for i in range(6):
        for j in range(i+1,6):
            if a[i,j]:
                exponent-=a[i,j]*mul(ops[i],ops[j])/(2*k)
    left=s.eye(64)
    power=s.eye(64)
    for n in range(1,4):
        power=mul(power,exponent)
        left+=power/s.factorial(n)
    assert mul(power,exponent)==s.zeros(64)
    diagonal=[]
    for mask in range(64):
        z=s.prod(b.diagonal())
        for i in range(6):
            if mask & (1<<i):
                z*=2*k/b[i,i]
        diagonal.append(s.factor(z))
    middle=s.diag(*diagonal)
    out=mul(mul(left,middle),left.H)
    assert out==out.H
    return out,left,diagonal


def majorana(rows,k):
    n=len(rows)
    d=s.zeros(12*n)
    for t,links in enumerate(rows):
        block=s.eye(12)
        for gamma,u in zip(GI,links):
            block-=k*(s.kronecker_product(s.eye(4)-gamma,u)
                       +s.kronecker_product(s.eye(4)+gamma,u.T))
        d[t*12:(t+1)*12,t*12:(t+1)*12]=block
        if t+1<n:
            d[t*12:(t+1)*12,(t+1)*12:(t+2)*12]= -k*s.kronecker_product(s.eye(4)-G0,s.eye(3))
            d[(t+1)*12:(t+2)*12,t*12:(t+1)*12]= -k*s.kronecker_product(s.eye(4)+G0,s.eye(3))
    return s.kronecker_product(s.eye(n),s.kronecker_product(C,s.eye(3)))*d


def main():
    for g in [G0]+GI:
        assert g==g.H and g*g==s.eye(4)
        assert C*g==-g.T*C
    assert C==-C.T and C.det()==1
    rows=[
        [rotation(4,1,0,0),rotation(5,0,1,0),s.eye(3)],
        [rotation(5,1,0,0),rotation(7,0,1,0),s.eye(3)],
    ]
    certificates=[]
    for k in (s.Rational(1,7),s.Rational(83,500),s.Rational(1,6)):
        operators=[]
        slices=[]
        for links in rows:
            assert links[0]*links[1]!=links[1]*links[0]
            for u in links:
                assert u.T*u==s.eye(3) and u.det()==1
            operator,left,diagonal=fock_density(links,k)
            operators.append(operator)
            assert all(x>0 for x in diagonal)
            assert left.det()==1
            v=pfaffian(majorana([links],k))
            assert v == -operator[0,0]
            slices.append({"one_slice_pfaffian":str(v),"fock_vacuum":str(operator[0,0])})
        words=[(0,),(0,1),(0,1,0),(0,0,1)]
        if k==s.Rational(1,7):
            words.append((0,1,0,1,1,0))
        word_results=[]
        for word in words:
            product=s.eye(64)
            for i in word:
                product=mul(product,operators[i])
            matrix=majorana([rows[i] for i in word],k)
            value=pfaffian(matrix)
            ratio=s.factor(value/product[0,0])
            assert ratio==(-1)**len(word)
            if len(word)<=2:
                determinant=QQ_I.to_sympy(DomainMatrix.from_Matrix(matrix).convert_to(QQ_I).det())
                assert value**2==determinant
            word_results.append({"word":list(word),"Majorana_dimension":matrix.rows,
                                 "Pfaffian":str(value),
                                 "Fock_vacuum_product":str(product[0,0]),
                                 "Pfaffian_to_Fock_ratio":str(ratio),
                                 "orientation_checked":True})
        certificates.append({"kappa":str(k),"slices":slices,"word_checks":word_results})
    print(json.dumps({"scope":"Exact finite algebraic certificates; all-volume theorem is in the proof note.",
                      "certificates":certificates,"passed":True},indent=2))


if __name__=="__main__":
    main()
