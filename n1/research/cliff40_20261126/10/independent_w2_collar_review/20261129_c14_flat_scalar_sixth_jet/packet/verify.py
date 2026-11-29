from itertools import combinations
from fractions import Fraction as F
from poly import m,scale,add,mul
def power(p,n):
 out=m(0,0,0,0)
 for i in range(n):out=mul(out,p)
 return out
def limit(p,n):return {e:v for e,v in p.items() if sum(e)<=n}
def check():
 xs=[m(*(int(i==j) for i in range(4))) for j in range(4)]
 Q=[power(x,2) for x in xs]; P=add(*Q); PP=power(P,2)
 S4=add(*(power(x,2) for x in Q)); pairs=list(combinations(range(4),2)); triples=list(combinations(range(4),3))
 P2=add(*(mul(Q[i],Q[j]) for i,j in pairs))
 f4=add(scale(S4,F(1,360)),scale(P2,F(1,144)))
 da=scale(add(PP,scale(S4,-4)),F(1,720))
 B5=[]
 for j in range(4):
  ax=scale(mul(xs[j],add(P,scale(Q[j],-4))),F(1,720))
  B5.append(add(mul(xs[j],add(scale(PP,F(1,144)),scale(f4,-1),scale(da,-2))),mul(P,ax)))
 target=add(scale(P,F(1,2)),scale(PP,F(-1,24)),scale(mul(P,add(S4,scale(P2,-7))),F(1,720)))
 sixth_from_gw=add(*(mul(x,b) for x,b in zip(xs,B5)),scale(power(P,3),F(-1,144)))
 assert {e:v for e,v in target.items() if sum(e)==6}==sixth_from_gw
 C=[add(scale(x,F(1,2)),scale(power(x,2),F(-1,24)),scale(power(x,3),F(1,720))) for x in Q]
 S=add(*C); e2=add(*(mul(C[i],C[j]) for i,j in pairs))
 m21=add(*(mul(mul(C[i],C[j]),add(C[i],C[j])) for i,j in pairs))
 e3=add(*(mul(mul(C[i],C[j]),C[k]) for i,j,k in triples))
 coeff=[F(1),F(-1,3),F(-11,90),F(-7,30)]
 assert limit(add(*(scale(x,c) for x,c in zip([S,e2,m21,e3],coeff))),6)==target
 assert target[(6,0,0,0)]==F(1,720) and target[(4,2,0,0)]==F(-1,120) and target[(2,2,2,0)]==F(-7,240)
 assert sum(c*n for c,n in zip(coeff,[8,24,96,32]))==F(-96,5)
 assert limit(mul(power(S,2),e2),6)=={}
 assert F(1,2)-F(11,90)-F(1,3)>0 and F(1)-F(3,8)*F(41,90)>0
 print('PASS exact W4 scalar degree six, UV sign obstruction and range-four lower repair')
if __name__=='__main__':check()
