from math import ceil
count=0
for L in (3,5,7,9):
    for M in (2,3,4,5):
        N=L*M
        P=2*N
        for c in range(N):
            def parent(k): return ((((k-1)//2)%N-c+(L-1)//2)//L)%M
            def floorparent(k): return ((k-2*c+L-2)//(2*L))%M
            for x in range(P):
                assert parent(x)==floorparent(x)
                for y in range(P):
                    dc=min((parent(y)-parent(x))%M,(parent(x)-parent(y))%M)
                    for dx in (0,1):
                        for dy in (0,1):
                            a,b=2*x+dx,2*y+dy
                            d=min((a-b)%(2*P),(b-a)%(2*P))
                            assert dc<=ceil((d+1)/(4*L)),(L,M,c,x,y,dx,dy,dc,d)
                            count+=1
print("PASS",count)
