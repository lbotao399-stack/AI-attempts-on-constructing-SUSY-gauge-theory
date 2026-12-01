from fractions import Fraction as F
assert 2*96**2*4==73728
for n in (36,39,42,60,90,999):
    V=n**4;t=n//3;r=96*n**3
    ds=(12*V-2*t,12*V-2*t-1)
    assert r>=16 and r-8>=F(r,2)
    assert 12*V*F(8,r)==n
    assert [12*V-d-1 for d in ds]==[2*t-1,2*t]
for b in (F(4),F(6),F(12),F(80)):
    LB,LE,UB,UE= F(1,71),F(7,41),F(13,5),F(3,17)
    for t in range(2,20):
        lp=8/b**2*(LB*LE)**t/(UB*UE)**(t-1)
        ld=16/b**2*LB**(t+1)*LE**t/(UB**t*UE**(t-1))
        assert ld/lp==2*LB/UB
for d in (1,2,10,60):
    for q in (F(7,4),F(3,2),F(8),F(64)):
        assert sum(q**k for k in range(d))==(q**d-1)/(q-1)<q**d/(q-1)
print('exact two-leading-floor, determinant degree and adaptive Cauchy constants passed')
