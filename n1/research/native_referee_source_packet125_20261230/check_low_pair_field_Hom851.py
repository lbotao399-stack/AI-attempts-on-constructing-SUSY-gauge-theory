from collections import Counter
# twice-spins, exact discrete charge mod4 from original Algebra character list
def cg(a,b): return range(abs(a-b),a+b+1,2)
def tensor(A,B):
 out=Counter()
 for (j,k,r),m in A.items():
  for (l,h,s),n in B.items():
   for x in cg(j,l):
    for y in cg(k,h):out[x,y,(r+s)%4]+=m*n
 return out
def ir(j,k,r,n=1):return Counter({(j,k,r%4):n})
V3=ir(1,1,0)+ir(0,0,2,2)
odd={'W+':ir(3,0,1),'Lambda+':ir(1,0,1),'barJTL+':ir(1,2,1),
     'W-':ir(0,3,-1),'barLambda-':ir(0,1,-1),'JTL-':ir(2,1,-1)}
q=ir(1,0,-1)
def hom(A,B):return sum(n*B[r] for r,n in A.items())
out={name:(hom(tensor(tensor(q,V),ir(1,1,0)),V3),
           hom(tensor(tensor(q,V),ir(0,0,2,2)),V3))
     for name,V in odd.items()}
assert list(out.values())==[(1,0),(2,4),(2,0),(0,0),(2,2),(2,2)]
assert sum(sum(x) for x in out.values())==17
assert sum(sum(x) for k,x in out.items() if not k.startswith('W'))==16
print(out)
print('PASS all lowest field-valued pair contact Hom multiplicities (before reflection constraints): 17 plus-charge slots, 16 in q(V3)/barq(V3) generated odd directions.')
