from fractions import Fraction as Q
from itertools import product
# Exact symmetric moment law diagnostic with arbitrary changing centered linear coefficients.
zs=range(-7,8)
weights={z:Q(1,15) for z in zs}
count=0
for A,B,C,D in product(range(-2,3),repeat=4):
    for x in [Q(0),Q(1,7),Q(-2,9)]:
        a=A+B*x;l=lambda z:(C+D*x)*z
        assert sum(weights[z]*(a+l(z)) for z in zs)==a
        chi=lambda z:Q(1) if abs(z)<=3 else (Q(0) if abs(z)>=5 else Q(1,2))
        raw=lambda z:a+l(z)+Q(z*z,31)
        principal=lambda z:chi(z)*raw(z)
        companion=lambda z:raw(z)-principal(z)
        assert all(companion(z)==0 for z in zs if abs(z)<=3)
        # Whole cancellation must include cutoff error under same normalization.
        assert sum(weights[z]*(principal(z)-(a+l(z))) for z in zs)==sum(weights[z]*(chi(z)*(raw(z)-a-l(z))+(chi(z)-1)*(a+l(z))) for z in zs)
        count+=1
print(f'PASS {count} exact normalized reference/principal/companion identities')
