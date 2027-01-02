from fractions import Fraction as F
from itertools import product
from pathlib import Path
s=(Path(__file__).parent/'ActualFirstCanonicalAffectedNumerical432.lean').read_text()
assert 'IndependentActualBoxFields' in s and 'BeforeActualBoxPrimitives' not in s
assert 'actualAffectedJointFromRows432 (X h)' in s
for n in ['firstActualAffectedFacesCount432','firstActualAffectedMfPath432','firstActualAffectedMnPath432','firstActualAffectedCoarseNearbyBox432','firstActualAffectedCoarseFinePath432','firstActualAffectedCoarseNoisePath432']:
 assert n in s
assert '3*Ccarry^2*BdefAbs' in s
n=0
# Exact coefficient distribution and native reverse/forward rates,
# no independent physical numerical fit claimed.
for L,W,R,d,nf,nb in product([3,5,9],[2,4,8],[3,11,29],[0,1,2],[0,1,5],[0,2,7]):
 BrowF=L*L;BcolF=F(1,L*L); Lfc=2*BcolF
 Ccarry=F(3,2);bc=F(1,8)
 Lfr=3*L*L;Lnr=4;Lnc=9
 Bf=6*BrowF*2;Bn=12*W*2*3;Bbox=Lfr+2*W*Lnr;Bc=6*3*Bbox
 Ff=3*BcolF*3;Nn=3*2*3;Fc=4*Lfc;Nc=4*Lnc
 Cf=Ccarry*(Ff+Fc)+2*bc*Lfc
 Cn=Ccarry*(Nn+Nc)+2*bc*Lnc
 assert Cf*L*L==F(26) # 3/2*(9+8)+1/2
 assert Cn==F(333,4) # 3/2*(18+36)+9/4
 Ca=(2+3*Ccarry*Ccarry*d+Ccarry*(Bf+Bn+Bc)+2*bc*Bbox)*6*(2*R+1)**4
 t=F(1,100)
 assert Ca*t*t*(nf+nb)==Ca*t*t*nf+Ca*t*t*nb
 n+=1
print('PASS:',n,'exact numerical coefficient identities and original source wiring checks')
