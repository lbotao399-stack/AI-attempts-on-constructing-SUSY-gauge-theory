"""Exact finite union/restriction/same-completion tests, not actual covariance field."""
from random import Random
r=Random(20270102)
for _ in range(200):
 n=40; I=[(x,c) for x in range(n) for c in range(3) if x%5!=0]
 S=set(r.sample(range(n),12));T=set(r.sample(range(n),13))
 Z=set(r.sample(I,9));W=set(r.sample(I,7))
 def used(S,Z):return {(x,c) for x,c in I if x in S}|Z
 U,K=used(S,Z),used(S|T,Z|W)
 assert K==U|used(T,W)
 z={i:r.randrange(-10,11) for i in K}
 u={i:r.randrange(-10,11) for i in I}
 def completion(U,z,u):return {i:z[i] if i in U else u[i] for i in I}
 full=completion(K,z,u)
 assert completion(U,{i:z[i] for i in U},full)==full
 # every old raw link has all original active color coordinates
 old=completion(U,{i:z[i] for i in U},u)
 assert all(old[i]==full[i] for i in I if i[0] in S)
print("PASS 200 fixed active-color raw/explicit Used union and nested completion checks")
