from itertools import product
from fractions import Fraction as Q
# Fixed finite structural roster toy, analogous to construction:
# select endpoints from complete potential and active mask before logs.
# Numerical log assignments may vanish or differ arbitrarily.
n=0
for L in (3,5):
    # actual literal three-axis analog of complete path support set,
    # used here solely to diagnose dependency logic, not physical bound.
    P=(2+3)*L-1
    for active in ({-2,4},{0},{1000},set()):
        def pot(b):return set(range(L*b-P,L*(b+1)+P+1))
        bs=range(-3,4)
        sel={b for b in bs if active&pot(b)}
        endpoints={x for b in sel for x in (b,b+1)}
        for choice in (-9,0,7):
            # table stores geometry+log; geometry projection must be identical.
            data={b:(b,b+1,tuple(sorted(pot(b))),choice) for b in bs}
            repl={b:(b,b+1,data[b][2],0 if b in endpoints or b+1 in endpoints else 4) for b in bs}
            assert {b for b in bs if active&set(data[b][2])}==sel
            assert {b for b in bs if active&set(repl[b][2])}==sel
            assert all(repl[b][:3]==data[b][:3] for b in bs)
            n+=1
# selected Gram and actual chart row bank must be same with frozen f
# excluded from Gram; identity completion at inactive columns exact.
for active in ((True,False,True),(False,False,False),(True,True,True)):
    rows=[(Q(1),Q(2),Q(3)),(Q(-2),Q(1),Q(4))]
    A=[[row[i] if active[i] else Q(0) for i in range(3)] for row in rows]
    gram=[[sum(row[i]*row[j] for row in A)+(int(i==j and not active[i])) for j in range(3)] for i in range(3)]
    assert all(gram[i][j]==int(i==j) for i in range(3) if not active[i] for j in range(3))
    n+=1
print(f'PASS {n} exact structural/identity-completion diagnostics, not a physical bound')
