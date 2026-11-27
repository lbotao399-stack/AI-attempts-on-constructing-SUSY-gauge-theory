from pathlib import Path
from collections import Counter, deque
exec(Path('e07_nine_outer_open_patch.py').read_text().split('# Scalar exact outward estimates.')[0])
Eall={(z,a) for z in L for a in range(4)}
Wread={e for z,a,b in inc for e in word(z,plane(a,b))}-A
busy=(ld|Wread)-A
quiet=Eall-A-busy
# No quiet edge may touch the exact direct observable, any Wilson active incidence, or the q Haar word.
assert not quiet&(ld|Wread|set(marked)|A)
assert len(busy)+len(quiet)==5175
def nt(edge):
 x,d=edge; return x,sh(x,d,1)
# Rooted busy-only spanning tree; the entire independent quiet set remains outside the gauge tree.
seen={root}; todo=deque([root]); tb=[]
while todo:
 x=todo.popleft()
 for i in range(4):
  for j in (1,-1):
   y=sh(x,i,j); edge=(x if j>0 else y,i)
   if y not in seen and edge in busy:
    todo.append(y); seen.add(y); tb.append(edge)
print('exact full direct and active-Wilson read union',len(busy),'genuine quiet',len(quiet),'quiet by direction/time',dict(sorted(Counter((x[0],a)for x,a in quiet).items())))
print('busy-only graph size',len(seen),'tree',len(tb),'quiet tree old',len(quiet&set(tree)))
print('physical quiet probe candidates',sorted(quiet)[:8])
if len(seen)==1296:
 print('all quiet variables are independent rooted gauge coordinates')
par={x:x for x in L}
def find(x):
 while par[x]!=x:
  par[x]=par[par[x]]
  x=par[x]
 return x
tbmin=[]
for group in (busy,quiet):
 for e in sorted(group):
  x,y=map(find,nt(e))
  if x!=y:par[x]=y;tbmin.append(e)
assert len(tbmin)==1295 and len({find(x)for x in L})==1
qr=quiet-set(tbmin); br=busy-set(tbmin)
assert len(qr)+len(br)==3880
print('actual minimal-quiet tree',len(set(tbmin)&quiet),'quiet residual',len(qr),'busy residual',len(br))
print('distinct actual rooted-gauge quiet holdout links', sorted(qr)[:3])
# Literal Wilson/source blocker structure for next exact derivative tier.
Wpl=[(z,a,b,set(word(z,plane(a,b)))-A)for z,a,b in inc if (z,a,b)!=(q[0],0,3)]
assert len(Wpl)==53
qpl=[(z,a,b,sorted(rr)) for z,a,b,rr in Wpl if q in word(z,plane(a,b))]
assert len(qpl)==5
Sm=set()
for a,b in combinations(range(1,4),2):
 w=plane(a,b)
 for k in range(4):Sm.update(word((0,0,0,0),w[k:]+w[:k]))
Ttrans={(z,0)for z in L if z[0] in (2,3)}
print('5 unmarked q plaquette spectator triples',qpl)
print('real next ports Wilson unmarked exterior',len(set().union(*(x[3]for x in Wpl))),
 'moving marked spectators',len(set(marked)-A),'magnetic B0 spectators',len(Sm),'outer D4 transport edges',len(Ttrans),
 'B0/Wilson overlap',len(Sm&Wread),'D4transport/Wilson overlap',len(Ttrans&Wread))
