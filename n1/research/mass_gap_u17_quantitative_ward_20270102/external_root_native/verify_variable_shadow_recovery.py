from fractions import Fraction as Q
import random
rng=random.Random(20270102)
for _ in range(200):
    q=Q(1,8); gain=Q(3,2)
    # arbitrary primary crossing widths/radii, possibly huge.
    states=[(Q(1,rng.randint(10,1000)),Q(rng.randint(100,100000))) for k in range(3)]
    targets=[(Q(1,2**k),Q(3+k),Q(10+2*k)) for k in range(3)]
    for k,(wt,b,mt) in enumerate(targets):
        steps=0
        while states[k][0]<wt or states[k][1]>mt:
            w,a=states[k]; states[k]=(min(wt,gain*w),b+q*a)
            # finite worsened later-degree state; no stability until its phase
            for j in range(k+1,3):
                x,y=states[j]; states[j]=(x/2,2*y+1)
            for j in range(k):
                x,y=states[j]; W,B,M=targets[j]
                states[j]=(W,B+q*y)
                assert states[j][1]<=M
            steps+=1
            assert steps<500
    for (w,a),(W,B,M) in zip(states,targets):
        assert w==W and a<=M
print("PASS 200 exact rational triangular recovery schedules with narrow crossing widths and larger later-degree radii.")
