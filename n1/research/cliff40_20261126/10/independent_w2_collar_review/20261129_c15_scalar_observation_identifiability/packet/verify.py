from fractions import Fraction as F
for t in (F(0),F(1,7),F(4,7),F(1)):
    z=lambda u,v:1+u*v/3
    w={u:z(u,t)/2 for u in (-1,1)}
    assert min(w.values())>0 and sum(w.values())==1
    for s in (F(-1,20),F(0),F(1,20)):
        assert sum(w[u]*z(u,t+s)/z(u,t) for u in w)==1
    assert sum(w[u]*F(u,3)/z(u,t) for u in w)==0
assert z(1,F(1))/z(-1,F(1))==2
print('exact W scalar control: all tested coarse conditional ratios 1, scores 0, fine ratio 2')

