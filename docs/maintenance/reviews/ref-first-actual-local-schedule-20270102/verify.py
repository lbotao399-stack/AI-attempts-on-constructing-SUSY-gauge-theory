from fractions import Fraction as Q
from itertools import product
count=0
# Exact scalar coefficient choices, owner/magnitude margins and threshold comparability.
for cd,cdc,k,d,W,F,N in product([Q(1,8),Q(1,2),Q(3,4)],[Q(1,7),Q(1,3)], [Q(1,2),Q(2)], [Q(1,8),Q(2,5)], [Q(1),Q(7)], [Q(1,20),Q(3)], [Q(1),Q(18)]):
    bf=min(Q(1,16),cd/32);bc=cdc/16
    assert 0<bf<min(Q(1,8),cd/16) and 0<bc<cdc/8
    I=37
    c=min(cd*d*d,bf,k*W*W,cdc/4)/(8*(I+1))
    mu=min(cdc/8,bf/(8*max(1,F)),k*W/(4*max(1,N)))/2
    for t,ratio in product([Q(1,100),Q(1,10)], [Q(1,2),Q(1),Q(2)]):
        tc=t*ratio
        assert c*(I+1)<=min(cd*d*d,bf,k*W*W)/4
        assert c*(I+1)*t*t<=cdc*tc*tc/4
        assert mu*t<=cdc*tc/4 and mu*2*F<=bf/4 and mu*N/W<=k/4
        count+=1
print(f'PASS {count} exact scalar schedule and owner-margin checks')
