import random
rng=random.Random(129)
count=0
for n in range(2,15):
    for _ in range(50):
        perm=list(range(n)); rng.shuffle(perm)
        signs=[rng.choice([-1,1]) for _ in range(n)]
        coef={(i,j):complex(rng.randrange(-5,6),rng.randrange(-5,6))
              for i in range(n) for j in range(i+1,n)}
        def K(i,j):
            return 0 if i==j else coef[i,j] if i<j else -coef[j,i]
        T={(i,j):signs[i]*signs[j]*K(perm[i],perm[j])
           for i in range(n) for j in range(i+1,n)}
        for i in range(n):
            for j in range(n):
                actual=0 if i==j else T[i,j] if i<j else -T[j,i]
                assert actual==signs[i]*signs[j]*K(perm[i],perm[j])
                count+=1
        weights={(i,j):rng.randrange(1,7) for i in range(n) for j in range(i+1,n)}
        assert sum(weights[min(i,j),max(i,j)]*(abs(K(i,j).real)+abs(K(i,j).imag))
                   for i in range(n) for j in range(n) if i!=j)==2*sum(
                       weights[i,j]*(abs(v.real)+abs(v.imag)) for (i,j),v in coef.items())
print(count,'ordered signed shift checks; 650 two-to-one weighted checks PASS')
