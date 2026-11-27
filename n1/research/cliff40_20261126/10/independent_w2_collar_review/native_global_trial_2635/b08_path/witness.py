from fractions import Fraction as F
# q(t)=((1-t²)/(1+t²), 2t/(1+t²),0,0), same original U1 seam cycle.
def q(t):return (1-t*t)/(1+t*t),2*t/(1+t*t)
for t in (F(0),F(1,7),F(1,2),F(1)):
 a,b=q(t)
 assert a*a+b*b==1 and q(-t)==(a,-b)
assert q(F(0))==(1,0) and q(F(1))==(0,1)
# Native bare negative end exact endpoint evidence comes from pole.py and reg.py.
oldD=(F(-11943938),F(-11943934))
newD=(F('8.6864650e-5'),F('8.6873327e-5'))
assert oldD[1]<0<newD[0]
oldP=(F(-995329),F(-995327))
newP=(F('2.3242044e-5'),F('2.3245905e-5'))
assert oldP[1]<0<newP[0]
print('same minus-mass endpoint, raw D and P reverse sign because Z both strictly positive')
print('on all continuous full native normalized paths joining these geometries, a raw D zero occurs or positive Z is lost; cannot stay D-safe')
N=36;eta=F(1,12*N**4)
scrit=F(N*N,2*(12*N**4-4))
w=lambda s:1/(4+F(N*N)/(2*s))
assert w(scrit)==eta and F(3215,10**8)<scrit<F(3216,10**8)
print('exact certified positive-normalization threshold s >',scrit,float(scrit))
