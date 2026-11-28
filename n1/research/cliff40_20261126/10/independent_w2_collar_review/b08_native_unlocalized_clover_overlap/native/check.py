from fractions import Fraction as F
N=36; m=F(1,2592); V=N**3; k=1/(2*(4+m))
assert 1-2*k/(1-6*k)==m/(1+m)
assert 2*k<1
norm_sq=V*3*4*F(1,16)
assert norm_sq==F(3*V,4)
assert (m/(1+m))*norm_sq>13
# Each literal 4-leaf loop anchored at 0. Distinct leaves have a unique edge.
zero=(0,0,0)
def loop(order):
 x=zero; out=set()
 for i,s in order:
  y=tuple((v+(s if j==i else 0))%N for j,v in enumerate(x))
  out.add((x if s>0 else y,i)); x=y
 assert x==zero and len(out)==4
 return out
def leaves(a,b):
 return [loop(o) for o in ([(a,1),(b,1),(a,-1),(b,-1)],[(b,1),(a,-1),(b,-1),(a,1)],[(a,-1),(b,-1),(a,1),(b,1)],[(b,-1),(a,1),(b,1),(a,-1)])]
rows=leaves(1,2)+leaves(0,2)
for i,a in enumerate(rows):
 for b in rows[i+1:]: assert a-b and b-a
print('PASS eight literal N36 leaves have distinct edges; exact physical CAR norm and overlap >13')
