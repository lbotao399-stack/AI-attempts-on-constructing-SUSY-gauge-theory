from itertools import combinations
from collections import Counter
# Original carried order: 16 sites; color (i,j,k); four original spins.
n=192
s=tuple((-1,1,-1)[(a//4)%3] for a in range(n))
assert Counter(s)=={1:64,-1:128}
I=(4,5,6,9)
assert tuple(((a//4)%3,a%4) for a in I)==((1,0),(1,1),(1,2),(2,1))
ss=tuple(s[a] for a in I)
assert ss==(1,1,1,-1)
pairs=((0,1,2,3,1),(0,2,1,3,-1),(0,3,1,2,1))
assert all(ss[a]*ss[b]*ss[c]*ss[d]==-1 for a,b,c,d,_ in pairs)
# Neither an arbitrary quartet nor applying just the global conjugation without seam is sufficient.
even=(4,5,8,9)
assert all(s[even[a]]*s[even[b]]*s[even[c]]*s[even[d]]==1 for a,b,c,d,_ in pairs)
from math import comb
assert sum(comb(128,k)*comb(64,4-k) for k in (1,3))==27181056
print('PASS native ordered jjjk: each covariance has one even and one odd original pair; 27,181,056 odd source quartets')
print('PASS j,j,k,k even negative control: rule deliberately leaves it undecided')
