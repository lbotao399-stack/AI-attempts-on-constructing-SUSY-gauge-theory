from itertools import product
checks=0
# Every true seed's own halo is retained in its full owner; if projected
# source hits any halo the owner joins, even after two geometry extensions.
for n in range(1,8):
    universe=set(range(n))
    for owners in product(range(2),repeat=n):
        halo=[{i,(i+1)%n} for i in range(n)]
        full={g:set().union(*(halo[i] for i in range(n) if owners[i]==g)) for g in range(2)}
        for bits in product((0,1),repeat=n):
            D={i for i in range(n) if bits[i]}
            hit={g for g in full if full[g]&D}
            for i in range(n):
                if D&halo[i]:assert owners[i] in hit
                if not hit:assert not D&halo[i]
                checks+=1
print('actual full-owner halo structural incidence:',checks)
