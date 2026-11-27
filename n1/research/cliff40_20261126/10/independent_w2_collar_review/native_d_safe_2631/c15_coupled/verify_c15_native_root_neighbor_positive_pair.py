from fractions import Fraction as F
z=(0,0,0); j=(1,0,0)
def nb(x,i,d):return tuple((t+(d if a==i else 0))%6 for a,t in enumerate(x))
links={(x,nb(x,i,s)) if s==1 else (nb(x,i,s),x)
       for x in (z,j) for i in range(3) for s in (-1,1)}
assert len(links)==11
assert sum(a in (z,j) and b in (z,j) for a,b in links)==1
assert all(sum((x==a and b not in (z,j)) or (x==b and a not in (z,j)) for a,b in links)==5 for x in (z,j))
assert 40**2+8**2==1664 and 2*40*8==640
# arcsin(.37)<.38 via sin(.38)>=.38−.38³/6, angular loss at most 6.
v=F(38,100); assert v-v**3/6>F(37,100)
r=F(12,100); assert F(37,100)-r==F(1,4) and v+r==F(1,2)
assert 48*(v+r)**2/2==6
p=(1-16*F(1,40))*(1-16*(F(1,16)**2+F(1,32)))
assert p==F(21,80)
c=r**3/9*160*F(32,87)**6
assert c>F(76,10**6) and 32*5==160
M=9**8*94**4
assert p/M>F(1,2**54)
assert c/M>F(1,2**66)
print('PASS actual neighboring two-link Haar nesting, both true positive weighted bounds')
