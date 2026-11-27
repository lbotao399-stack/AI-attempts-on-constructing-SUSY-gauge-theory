from count import *
A={}
for x in product(range(N),repeat=3):
 for i in range(3):
  if tree(x,i):continue
  xx=shift(x,2)
  a,b,c=x
  if i<2 and c%2==0 and not tree(xx,i):
   A[x,i]=(1,(x,i));A[xx,i]=(2,(x,i))
  elif (x,i) not in A:A[x,i]=(0,None)
counts=Counter(y for y,_ in A.values()); tab=Counter()
for x in product(range(N),repeat=3):
 for i,j in combinations(range(3),2):
  ls=[(x,i),(shift(x,i),j),(shift(x,j),i),(x,j)]
  terms=[A[q] for q in ls if q in A]
  pair=[p for a,p in terms if a==1 and (2,p) in terms]
  assert len(pair)<=1
  c=Counter(a for a,p in terms if p not in pair)
  tab[c[0],c[1]+c[2],c[2]+len(pair)]+=1
if __name__=='__main__':
 import mpmath as m
 z=lambda k: 2*m.besseli(1,k)/k
 A=lambda k:m.besseli(2,k)/m.besseli(1,k)
 arr={k:(A(k),k*A(k)-m.log(z(k))) for k in range(8,81)}
 def f(x,y,b):
  u,du=arr[b];v,dv=arr[x];w,dw=arr[y]
  return (8*sum(c*u**i*v**j*w**k for (i,j,k),c in tab.items())-(counts[0]*du+counts[1]*dv+counts[2]*dw))/(3*N**3)
 print(counts,tab)
 print(max((float(f(x,y,29)),x,y) for x in range(16,49) for y in range(20,81)))
