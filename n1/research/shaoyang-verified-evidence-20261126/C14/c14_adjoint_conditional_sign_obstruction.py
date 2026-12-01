from itertools import product

vertices = list(product(range(2), repeat=3))
edges = [(x, d) for x in vertices for d in range(3) if x[d] == 0]
theta = {((0,0,0),0):-2, ((0,0,0),1):-5, ((0,0,1),0):-1, ((0,1,0),0):1, ((1,0,0),1):-1}

def inc(x, d):
    z=list(x); z[d]+=1; return tuple(z)

faces=[]
for a in range(3):
    b,c=(a+1)%3,(a+2)%3
    for i in range(2):
        x=tuple(i if t==a else 0 for t in range(3))
        cycle=[(x,b),(inc(x,b),c),(inc(x,c),b),(x,c)]
        faces.append([(e,(1 if i else -1)*s) for e,s in zip(cycle,[1,1,-1,-1])])
angles=[sum(s*theta.get(e,0) for e,s in f) for f in faces]
assert angles==[5,-1,-1,-1,-1,-1] and sum(angles)==0
signs=[-1 if 4*min(x%15,(-x)%15)>15 else 1 for x in angles]
assert signs==[-1,1,1,1,1,1]
pts = {e:i for i,e in enumerate(edges)}
for lift in product(range(2), repeat=len(edges)):
    after=[q*(-1)**sum(lift[pts[e]] for e,s in f) for q,f in zip(signs,faces)]
    assert after.count(-1)%2==1
print('outward oriented face angles',angles,'in units 2π/15; Bianchi exact')
print('conditional coupling signs',signs,'; all 4096 lift choices frustrated')
