from fractions import Fraction as F

# Deterministic 2-field, two-native-label arithmetic control, not sampled.
a=(F(2,3),F(3,5))
prior=((F(1,8),F(7,8)),(F(3,4),F(1,4)))
K=((F(1,4),F(3,4)),(F(2,3),F(1,6)))
W=tuple(sum(prior[u][t]*K[u][t] for t in range(2)) for u in range(2))
mass=tuple(a[u]*W[u] for u in range(2))
assert mass==(F(11,24),F(13,40))
for u,v in ((0,1),(1,0)):
    base_q=a[v]/sum(a)
    lhs=mass[u]*base_q*min(1,W[v]/W[u])
    rhs=mass[v]*(a[u]/sum(a))*min(1,W[u]/W[v])
    assert lhs==rhs
for u in range(2):
    assert sum(a[u]*prior[u][t]*K[u][t] for t in range(2))==mass[u]
    assert sum(a[u]*prior[u][t]*F(1) for t in range(2))==a[u]
# One candidate estimate held as extended-state component vs wrong fresh resampling.
def e_acc(u,v):
    return sum(prior[u][t]*prior[v][s]*min(1,K[v][s]/K[u][t]) for t in range(2) for s in range(2))
assert mass[0]*a[1]*e_acc(0,1)!=mass[1]*a[0]*e_acc(1,0)
print("joint and marginal agree, integrated label contributes 1, stale refreshed denominator fails DB")
