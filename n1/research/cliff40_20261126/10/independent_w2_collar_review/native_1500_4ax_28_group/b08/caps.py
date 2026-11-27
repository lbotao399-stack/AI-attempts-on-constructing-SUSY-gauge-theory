from face import reset,arms,deck
from fractions import Fraction as F
reset(F(39,100),F(2,5))
for n,lim in [('c',43),('tau',14),('r',32)]:
 L=lambda t:2*sum((max(abs(v.a),abs(v.b)) if hasattr(v,'a') else abs(v)) for cl in arms[t].values() for _,v in deck(cl,n))
 v=L(12) if n=='c' else (L(11)+L(13))/2
 assert v<lim
 print(n,float(v),lim)
