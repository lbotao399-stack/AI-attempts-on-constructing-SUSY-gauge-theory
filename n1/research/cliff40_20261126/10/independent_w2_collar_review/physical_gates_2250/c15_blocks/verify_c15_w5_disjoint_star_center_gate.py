from itertools import product
def check(nc,L):
    nf=nc*L
    sites=list(product(range(nf),repeat=4))
    coarse=list(product(range(nc),repeat=4))
    a=(0,0,0,0); b=(L,0,0,0)
    shift=lambda x,j,d,n:tuple((v+d*(i==j))%n for i,v in enumerate(x))
    star=lambda x:{(x,j) for j in range(4)}|{(shift(x,j,-1,nf),j) for j in range(4)}
    assert not star(a)&star(b)
    marks={}
    edge_sign=lambda x,j,h:h(x)*h(shift(x,j,1,nf))
    for u,v in product((0,1),repeat=2):
        h=lambda x:(-1)**(u*(x==a)+v*(x==b))
        e=lambda x,j:edge_sign(x,j,h)
        for x in sites:
            for i in range(4):
                for j in range(i+1,4):
                    assert e(x,i)*e(shift(x,i,1,nf),j)*e(shift(x,j,1,nf),i)*e(x,j)==1
        full=noshared=0; m=0
        for c in coarse:
            x=tuple(i*L for i in c)
            for j in range(4):
                y=shift(x,j,L,nf)
                sign=1
                for k in range(L): sign*=e(shift(x,j,k,nf),j)
                assert sign==h(x)*h(y)
                full+=sign
                if {x,y}=={a,b}:m+=1
                else:noshared+=sign
        marks[u,v]=(full,noshared)
    plus=[marks[1,1][i]+marks[0,0][i]-marks[1,0][i]-marks[0,1][i] for i in range(2)]
    assert m== (2 if nc==2 else 1) and plus==[4*m,0]
    assert [marks[x][0]-marks[0,0][0] for x in ((1,0),(0,1),(1,1))]==[-16,-16,-32+4*m]
    print(f"PASS {nf}->{nc}, disjoint stars, m={m}, exact delta/z={plus}")
check(2,3);check(3,3)

