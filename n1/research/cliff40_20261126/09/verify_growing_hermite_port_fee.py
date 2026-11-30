from fractions import Fraction as F
from itertools import combinations
from math import prod, comb

def main():
    # Distinct-generator expansion: exact subset coefficient and product.
    n1=n2=n3=0
    for n in range(1,9):
        w=[F((i+1)%5+1, i+3) for i in range(n)]
        for H in (1,2,11,101):
            a=[H*x for x in w]
            coeff=[sum((prod(a[i] for i in I) for I in combinations(range(n),m)),F(0)) for m in range(n+1)]
            assert sum(coeff)==prod(1+x for x in a)
            for m,c in enumerate(coeff):
                assert c <= sum(a)**m / __import__('math').factorial(m)
            n1+=1
    # Max distance envelope per tag ≤ product of overinclusive coordinate pair factors.
    for h in (F(1),F(7),F(100)):
        for n in range(1,9):
            a=[h*F(1,2)**((3*i+2)%11) for i in range(n)]
            assert 1+max(a) <= prod(1+x for x in a)
            n2+=1
    # Tail envelope: if H<=2^k and d>=2k then H*2^-d<=2^-floor(d/2).
    for k in range(1,50):
        h=F(2)**k
        for d in range(2*k,2*k+50):
            assert h*F(1,2)**d <= F(1,2)**(d//2)
            n3+=1
    print(f"PASS: {n1} exact distinct-tag product/grade, {n2} max-to-product, {n3} geometric tail controls")
if __name__=='__main__': main()
