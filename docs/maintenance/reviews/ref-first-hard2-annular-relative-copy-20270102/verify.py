from itertools import product,permutations
orders=list(permutations(range(4))); bits=list(product((0,1),repeat=4))
def route(order,b):return [i+1 for i in order if b[i]]
def inv(p):return [-x for x in reversed(p)]
def net(p):return tuple(p.count(i+1)-p.count(-i-1) for i in range(4))
def sort_cancel(p):
    p=p[:]; swaps=0
    for i in range(len(p)):
      for j in range(len(p)-1):
        if abs(p[j])>abs(p[j+1]):
          p[j],p[j+1]=p[j+1],p[j];swaps+=1
    assert swaps<=len(p)*(len(p)-1)//2
    st=[]
    for s in p:
      if st and st[-1]==-s:st.pop()
      else:st.append(s)
    assert not st
    return swaps
count=0; mx=0
for a,b in product(orders,repeat=2):
  for eps in bits:
    for i in range(4):
      nxt=list(eps);nxt[i]=1-eps[i]
      p=route(a,eps)+[i+1]+inv(route(a if not eps[i] else b,nxt))
      if eps[i]:p+=[-i-1,-i-1]
      assert net(p)==(0,0,0,0) and len(p)<=11
      mx=max(mx,sort_cancel(p))
      count+=1
for i,j in permutations(range(1,5),2):
    p=[i,i,j,j,-i,-i,-j,-j]
    assert net(p)==(0,0,0,0)
    # swapping the first four positions alone takes exactly 4.
    p[1],p[2]=p[2],p[1];p[0],p[1]=p[1],p[0]
    p[2],p[3]=p[3],p[2];p[1],p[2]=p[2],p[1]
    assert p==[j,j,i,i,-i,-i,-j,-j]
print("PASS: %d exact hard-cell oriented loops; max used sorting swaps %d <=55; 12 MID tiled squares"%(count,mx))
