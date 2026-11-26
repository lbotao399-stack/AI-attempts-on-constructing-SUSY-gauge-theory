"""Integer certificate for the punctured two-block Majorana quadratic form."""
from fractions import Fraction
from itertools import combinations_with_replacement, permutations, product
from collections import Counter

# A positive witness in lexicographic order of the sorted absolute offsets.
WITNESS = (
    6072441, 9073240, 9798671, 10002769, 10065073, 9506367, 9884036,
    10024845, 10073892, 9997897, 10064099, 10092588, 10094445, 10109821,
    10119528, 9676668, 9933821, 10041152, 10081333, 10019394, 10073407,
    10097721, 10099575, 10113187, 10122020, 10061174, 10093352, 10109503,
    10111278, 10121188, 10128078, 10122771, 10129506, 10134573, 10138619,
    9773194, 9968308, 10054095, 10087773, 10036137, 10081279, 10102301,
    10104131, 10116274, 10124347, 10070882, 10098674, 10112957, 10114680,
    10123660, 10130023, 10125185, 10131397, 10136136, 10139955, 10092048,
    10110859, 10121162, 10122735, 10129651, 10134804, 10131027, 10136043,
    10140008, 10143287, 10137243, 10141094, 10144275, 10146987, 10149355,
)

def main():
    depths=(0,1,2,3,4)
    uses=Counter()
    for end in product((-1,0,1),repeat=4):
        axes=tuple(i for i in range(4) if end[i])
        paths=tuple(permutations(axes))
        for order in paths:
            prev=[0]*4
            for depth,axis in enumerate(order,1):
                uses[depth,tuple(prev),axis,end[axis]]+=Fraction(1,len(paths))
                prev[axis]=end[axis]
    per_layer=[max(p for (d,*_),p in uses.items() if d==depth) for depth in depths[1:]]
    assert per_layer==[10,Fraction(3,2),Fraction(1,2),Fraction(1,4)]
    assert 2*sum(per_layer)==Fraction(49,2)
    labels=list(combinations_with_replacement(range(5),4))
    assert len(labels)==len(WITNESS)==70 and min(WITNESS)>0
    row=dict(zip(labels,WITNESS))
    def witness(x):
        return row[tuple(sorted(map(abs,x)))]
    minimum=None
    for x in product(range(-4,5),repeat=4):
        center=max(map(abs,x))<=1
        weight=witness(x)
        # Apply 100 times the scalar comparison matrix, with Neumann boundary.
        image=4*weight if center else 0
        for axis,step in product(range(4),(-1,1)):
            y=list(x);y[axis]+=step
            if abs(y[axis])>4:continue
            bond=1 if center and max(map(abs,y))<=1 else 50
            image+=bond*(weight-witness(y))
        residual=2160*image-100*weight
        minimum=residual if minimum is None else min(minimum,residual)
    assert minimum>0
    assert Fraction(1,2592)/Fraction(1,2160)==Fraction(5,6)
    assert 2160<47**2
    print("Checked 216 internal link weights and 6561 scalar inequalities.")
    print("Minimum integer residual:",minimum)
    print("Restricted second Hermitian form > 1/4608 throughout the bare mass cap.")

if __name__=='__main__':main()
