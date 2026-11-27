from decimal import Decimal as D
import numpy as np
a=np.load('e07_C_streamed_gram.npz')
assert int(a['n'])==84240 and int(a['row'])==8
assert len(a['K'])==194580
def d(x):return D(str(float(x)))
kf=d(np.linalg.norm(a['K'])); bud=list(map(d,a['budget']))
dt=D(3)*bud[1];rnd=D('6e-10')*bud[0];dk=dt+rnd+D('1e-27')
x=D('.0241'); c=D('1.50'); w=D('1.92'); k=c*w*x*x
assert k<1
# True full joint law including exact positive Pf carrier: rank of C skew response is at most 32.
packed=D(120).sqrt()*(c/(1-k))**2
C=packed*(kf+dk)
WJ=D('1.345e-17')
margin=D('3.43e-14')
print('authentic C 48-charge dual Frobenius/port/round',kf,dt,rnd,'signed collapse',kf/(3*bud[0]))
print('coupled pointwise C rank≤32 packed Pf4 norm upper',packed,'αβx²',k)
print('GLOBAL full joint C 4+0 raw numerator abs upper',C,'without need to resolve sign or compute C tensor')
print('C and WJ same-law pure known abs cap',C+WJ,'fraction of gate',(C+WJ)/margin,'remaining margin strictly for 2+2 and odd and any other allowance',margin-(C+WJ))
