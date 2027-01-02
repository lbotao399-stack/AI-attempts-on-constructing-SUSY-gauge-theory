from itertools import product
checks=0
# Independent exact cutoff-centered parent arithmetic for raw odd root and MID soft cells,
# plus all four stored face links and L-length root connector coverage.
for L,M in product((3,5),(2,3,5)):
    n=L*M;c=(L-1)//2
    # Native MID parent centered half-cell; raw physical coordinates with cut offset s.
    def mid(q):return ((q+c)//L)%M
    def raw(q,s):return mid(((q-1+2*s)//2)%n)
    for a,R in product(range(M),range(M+1)):
        dist=lambda p:min((p-a)%M,(a-p)%M)
        mbox={x for x in range(n) if dist(mid(x))<=R+2}
        cbox={x for x in range(M) if dist(x)<=R+2}
        for y in range(M):
            if dist(y)<=R:
                for j in range(L):assert (L*y+j)%n in mbox
                assert (y+1)%M in cbox
                checks+=1
        for s in range(n):
            box={x for x in range(2*n) if dist(raw(x,s))<=R+2}
            for x in range(2*n):
                if dist(raw(x,s))<=R:
                    assert (x+1)%(2*n) in box
                    checks+=1
        for x in range(n):
            if dist(mid(x))<=R:assert (x+1)%n in mbox
print('exact physical box parent/neighbor/root-transport checks:',checks)
