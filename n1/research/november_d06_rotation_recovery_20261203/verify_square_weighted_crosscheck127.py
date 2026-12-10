from fractions import Fraction as F
from itertools import product
b=F('1.001');h=F('.12500001');c=lambda w:(w+1/w)/2;k=h*c(b)
spec={2:[2,-2],3:[2,-1,-1],4:[2,0,-2,0],6:[2,1,-1,-2,-1,1]}
count=0
for D,u,lower in [(2,'2.33','.00264'),(3,'2.41','.00191'),(4,'2.44','.00109'),(6,'2.45','.00118')]:
    def L(j):
        return sum(1/(1-k*(2*(3-j)+sum(n))) for n in product(spec[D],repeat=j))/D**j
    R=12*L(1)-6*L(2)
    gap=(1-h*(c(b*F(u))-c(b))*R)*(1-6*k)
    assert gap>F(lower)>F(1,20000)
    assert 6*h*b*F(u)*F(2,10**6)<F(1,50000)
    count+=1
pc=0
for a,b,c0 in product([F(i,8) for i in range(9)],repeat=3):
    vals=[]
    for x,y,z in product((0,1),repeat=3):
        p=(a if x else 1-a)*(b if y else 1-b)*(c0 if z else 1-c0)
        m=[0,4,6,6][x+y+z]
        assert m==4*(x+y+z)-2*(x*y+x*z+y*z)
        vals.append(p*m)
    e=sum(vals);p=max(a,b,c0)
    assert e==4*(a+b+c0)-2*(a*b+b*c0+c0*a) <= 12*p-6*p*p
    pc+=1
print(f'PASS {count} independent direct rational valence-coercivity/CT margins; {pc} exact independent-hit valence laws.')
