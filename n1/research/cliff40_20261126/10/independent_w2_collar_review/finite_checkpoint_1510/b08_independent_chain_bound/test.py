from confidence import *
assert root_upper(F(2))**2>=2 and (root_upper(F(2))-F(1,1<<48))**2<2
for n in (1,8,20,200):
 x=interval([0]*n,1,111,F(1,20))
 assert x["n"]==n and x["stationary"] is None
assert interval([0]*8,1,1,F(1,20),bias="1/10")["stationary"]==[F(-11,10),F(11,10)]
assert normalized((-1,2),(1,2))==(-1,2)
for z in [(0,1),(-3,-1),(2,1)]:
 try: normalized((1,2),z)
 except ValueError: pass
 else: raise AssertionError(z)
for y in [True, .1]:
 try: interval([y],1,1,F(1,20))
 except TypeError: pass
 else: raise AssertionError(y)
assert sample_floor(1,F(1,10),1,F(1,20))==1200
print("13 positive/negative checks, all exact, no native sample")
