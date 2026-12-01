"""Independent non-diagonal spatial-block Majorana transfer replay.

Uses exact exterior minors for the middle Fock operator and the draft
agent_positivity's Clifford/assembly helpers. The first-pair Pfaffian
elimination below is independent of its last-pair algorithm. This is an algebraic
cross-check, not the proof of all-size gauge positivity.
"""
import importlib.util
import itertools
import json
import sys
from pathlib import Path
import sympy as s
from sympy.polys.domains import QQ_I
from sympy.polys.matrices import DomainMatrix


source = (Path(sys.argv[1]) if len(sys.argv)>1
          else Path(__file__).with_name("verify_all_slabs.py"))
spec = importlib.util.spec_from_file_location("majorana_draft", source)
m = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)


def determinant(a):
    return QQ_I.to_sympy(DomainMatrix.from_Matrix(a).convert_to(QQ_I).det())


def first_pair_pfaffian(matrix):
    assert matrix == -matrix.T
    a=[[QQ_I.from_sympy(s.expand(x)) for x in row] for row in matrix.tolist()]
    answer=QQ_I.one
    while a:
        n=len(a)
        j=next((j for j in range(1,n) if a[0][j]),None)
        if j is None:
            return s.S.Zero
        if j != 1:
            a[1],a[j]=a[j],a[1]
            for row in a:
                row[1],row[j]=row[j],row[1]
            answer=-answer
        pivot=a[0][1]
        answer*=pivot
        for i in range(2,n):
            for j in range(i+1,n):
                a[i][j]+=(a[1][i]*a[0][j]-a[0][i]*a[1][j])/pivot
                a[j][i]=-a[i][j]
        a=[row[2:] for row in a[2:]]
    return QQ_I.to_sympy(answer)


def exterior_matrix(a):
    out = s.zeros(1 << a.rows)
    for degree in range(a.rows+1):
        subsets = list(itertools.combinations(range(a.rows), degree))
        for left in subsets:
            for right in subsets:
                i = sum(1 << k for k in left)
                j = sum(1 << k for k in right)
                out[i,j] = determinant(a.extract(left,right)) if degree else 1
    return out


def grassmann_product(left,right):
    out={}
    for i,a in left.items():
        for j,b in right.items():
            if i & j:
                continue
            swaps=sum(bin(j & ((1 << r)-1)).count('1')
                      for r in range(4) if i & (1 << r))
            key=i | j
            out[key]=s.expand(out.get(key,0)+(-1)**swaps*a*b)
    return {k:v for k,v in out.items() if v != 0}


def gaussian_inverse_orientation_check():
    # Variable order: bar(psi)_1, psi_1, bar(psi)_2, psi_2.
    # The top-coefficient integral obeys integral exp(-bar(psi)psi)=1.
    b=s.Matrix([[2,s.I],[-s.I,3]])
    assert b==b.H and b.det()==5
    exponent={}
    for i in range(2):
        for j in range(2):
            monomial=grassmann_product({1 << (2*i):1},{1 << (2*j+1):1})
            for key,value in monomial.items():
                exponent[key]=exponent.get(key,0)-b[i,j]*value
    square=grassmann_product(exponent,exponent)
    weight={0:1,**exponent}
    for key,value in square.items():
        weight[key]=weight.get(key,0)+value/2
    assert weight.get(15,0)==5
    contractions=s.zeros(2)
    for i in range(2):
        for j in range(2):
            insertion=grassmann_product({1 << (2*i+1):1},{1 << (2*j):1})
            contractions[i,j]=grassmann_product(weight,insertion).get(15,0)
    assert contractions==b.det()*b.inv()
    assert contractions!=b.det()*b.inv().T
    return {"determinant":5,"unnormalized_contractions":str(contractions),
            "inverse_not_transpose":True}


def fock_from_arbitrary_positive_spatial_block(links,k):
    b,a = m.slice_data(links,k)
    assert b == b.T
    assert not b.is_diagonal()
    assert all(determinant(b[:j,:j]) > 0 for j in range(1,7))
    assert a == -a.T
    annihilate = m.annihilators(6)
    exponent = s.zeros(64)
    for i in range(6):
        for j in range(i+1,6):
            exponent -= a[i,j] * m.mul(annihilate[i],annihilate[j])/(2*k)
    left = s.eye(64)
    power = s.eye(64)
    for n in range(1,4):
        power=m.mul(power,exponent)
        left+=power/s.factorial(n)
    assert m.mul(power,exponent) == s.zeros(64)
    middle = determinant(b) * exterior_matrix(2*k*b.inv())
    value = m.mul(m.mul(left,middle),left.H)
    assert value == value.H
    return value


def main():
    gaussian=gaussian_inverse_orientation_check()
    k=s.Rational(1,7)
    rows=[
        [m.rotation(4,1,2,0),m.rotation(5,0,1,2),m.rotation(7,2,1,1)],
        [m.rotation(6,2,1,1),m.rotation(7,1,0,2),m.rotation(5,1,2,1)],
    ]
    fock=[fock_from_arbitrary_positive_spatial_block(row,k) for row in rows]
    results=[]
    for word in [(0,),(0,1),(0,1,0)]:
        product=s.eye(64)
        for i in word:
            product=m.mul(product,fock[i])
        pf=first_pair_pfaffian(m.majorana([rows[i] for i in word],k))
        assert pf == (-1)**len(word)*product[0,0]
        results.append({"time_word":word,"ratio":str(s.cancel(pf/product[0,0]))})
        print("passed",word,flush=True)
    print(json.dumps({"gaussian_inverse_orientation":gaussian,
                      "non_diagonal_spatial_blocks":True,"exact_results":results},indent=2))


if __name__ == "__main__":
    main()
