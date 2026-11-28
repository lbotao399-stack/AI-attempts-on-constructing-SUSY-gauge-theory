from itertools import product,combinations
def add(x,axis,n):
    v=list(x);v[axis]=(v[axis]+1)%n;return tuple(v)
o=(0,0,0,0)
for n in (3,6):
    sites=list(product(range(n),repeat=4))
    def flips(mask): 
        found=[]
        for x in sites:
            for i,j in combinations(range(4),2):
                links=((x,i),(add(x,i,n),j),(add(x,j,n),i),(x,j))
                if sum(bool(mask(*e)) for e in links)%2:
                    found.append((x,i,j))
        return found
    bad=flips(lambda x,i: x==o and i==1)
    spatial=sum(i>0 for _,i,j in bad)
    assert (len(bad),spatial)==(6,4)
    assert not flips(lambda x,i: i==0 and x[0]==n-1)
    print(f'N={n}: spatial one-link mask flips {len(bad)} faces ({spatial} magnetic); temporal closed sheet flips 0; ΔA(I)={2*len(bad)}')
