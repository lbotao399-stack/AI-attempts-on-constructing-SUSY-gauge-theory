import random
rng=random.Random(20270102)
for _ in range(2000):
    L=rng.choice([3,5,9,27]); M=rng.randint(3,31)
    N=L*M
    root=[rng.randrange(M) for i in range(4)]
    c=(L-1)//2
    x=[L*r+c for r in root]
    vertices=[tuple(x)]
    D=rng.randint(0,8*L)
    for _ in range(D):
        j=rng.randrange(4); x[j]+=rng.choice([-1,1])
        vertices.append(tuple(x))
    def dist(p):
        d=[((a//L)-b)%M for a,b in zip(p,root)]
        return sum(min(a,M-a) for a in d)
    H=max(map(dist,vertices))
    assert L*H<=4*D+8*L
    assert D+L*H<=5*D+8*L
print("PASS: 2000 exact periodic integer connected-walk cases; max rooted radius and enlarged-length bound.")
