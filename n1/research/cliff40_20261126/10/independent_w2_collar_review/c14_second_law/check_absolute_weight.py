from fractions import Fraction as F
k=F(2592,20735)
b=1-6*k
assert b==F(5183,20735)>0
c=1-F(1,10000)
rect=(4-c*c)*(1-c*c)/(2-c*c)**2
assert rect==F(6000099960001,10004000199960001)
assert rect < F(1,1000)
point_update_factor=(1+4*k/b)**12
assert 1<point_update_factor<10**6
print("rank-two exact rectangle", rect, "native inverse floor", b)
