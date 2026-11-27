import json, math, itertools
D=6; V=D**3
verts=list(itertools.product(range(D),repeat=3))
edges=[(x,tuple((t+(i==j))%D for i,t in enumerate(x))) for x in verts for j in range(3)]
star={x:set() for x in verts}
for k,e in enumerate(edges):
 for x in e: star[x].add(k)
E=len(edges)
m=[[0,0,0] for _ in range(7)]
w=(-1,0,1)*2
for k in range(7):
 hist={j:0 for j in range(-3,4)}
 for a in itertools.combinations(w,k): hist[sum(a)]+=1
 for j in range(3):m[k][j]=hist[j]-hist[j+1]
p=[sum(row[j] for row in m) for j in range(3)]
assert p==[8,12,4]
assert [[sum(m[k][j] for k in range(par,7,2)) for j in range(3)] for par in range(2)]==[[4,6,2]]*2
cg=lambda x,y,z: int(abs(x-y)<=z<=x+y)
C=lambda n: p[n] if n<3 else 0
edge=sum(C(i)**2 for i in (1,2))
path2=sum(C(i)*C(j)*sum(C(s)*cg(i,j,s) for s in range(3)) for i,j in itertools.product((1,2),repeat=2))
star3=sum(C(i)*C(j)*C(k)*sum(C(s)*cg(i,j,t)*cg(t,k,s) for s,t in itertools.product(range(3),range(5))) for i,j,k in itertools.product((1,2),repeat=3))
path3={t:sum(C(i)*C(j)*sum(C(s)*cg(i,t,s) for s in range(3))*sum(C(s)*cg(j,t,s) for s in range(3)) for i,j in itertools.product((1,2),repeat=2)) for t in range(1,5)}
# Graph occurrence independently by generating every connected support without enumeration C(648,3).
pairs=set(); triples=set(); allstars=set()
for x, inc in star.items():
 pairs.update(itertools.combinations(sorted(inc),2)); allstars.update(itertools.combinations(sorted(inc),3))
for k,(x,y) in enumerate(edges):
 for a,b in itertools.product(star[x]-{k},star[y]-{k}):
  assert len(set(edges[a]+edges[b]))==4 # graph triangle free
  triples.add(tuple(sorted((a,k,b))))
assert triples.isdisjoint(allstars)
mixed=sum(E-len(set.union(*(star[v] for v in set(edges[a]+edges[b])))) for a,b in pairs)
matches2=math.comb(E,2)-len(pairs)
matches3=math.comb(E,3)-len(triples)-len(allstars)-mixed
dim=[8**V,E*edge*8**(V-2),len(pairs)*path2*8**(V-3)+matches2*edge**2*8**(V-4),
len(allstars)*star3*8**(V-4)+len(triples)*sum(path3.values())*8**(V-4)+mixed*path2*edge*8**(V-5)+matches3*edge**3*8**(V-6)]
assert dim[1]==1620*dim[0]
print(json.dumps(dict(V=V,E=E,occupations=m,topologies=dict(edges=E,pairs_adj=len(pairs),pairs_disj=matches2,stars=len(allstars),paths=len(triples),mixed=mixed,matches=matches3), multiplicities=dict(edge=edge,path2=path2,star3=star3,path3_by_middle_j=path3), dimensions_in_8_pow_210=[v//8**210 for v in dim],exact_total_parity_half=True), indent=2))
