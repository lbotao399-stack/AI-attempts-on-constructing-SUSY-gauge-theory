from fractions import Fraction as Q
r=Q(1,10**28)
def ex(x,N=120):
 t=Q(1);s=t
 for j in range(1,N+1):t*=x/j;s+=t
 return s,s+t*x/(N+1)/(1-x/(N+2))
a,b=Q('.00236177'),Q('.00236179')
assert b/a-1<Q('0.000009')
lw=-Q(1105920000,1600080001)
assert Q('-.012321')+lw-Q('.000010')>Q('-.704')
assert Q('-.004034')+lw+Q('.000010')<Q('-.695')
assert Q(1)/ex(Q('.704'))[1]>Q('.49')
assert Q(1)/ex(Q('.695'))[0]<Q('.50')
neg=(Q('3.250e-11')*a-2*10**13*r)/b
pos=(Q('5.4485e-11')*b+2*10**13*r)/a
assert neg>Q('3.16e-11') and pos<Q('5.54e-11')
net=neg-Q(1,2)*pos
assert net>Q('3.8e-12')
assert ex(Q(27))[0]>Q(1)/Q('3.8e-12')
print('actual paired exterior uncut marginal ratio in (.49,.50); matched repair weighted pair < -3.8e-12 times first marginal')
print('equal-Haar paired balls joint original-AP correction contribution < -exp(-1040027), no outside claim')
