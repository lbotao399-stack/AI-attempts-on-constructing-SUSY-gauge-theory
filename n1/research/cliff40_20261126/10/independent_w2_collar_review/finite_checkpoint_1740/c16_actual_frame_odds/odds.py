from fractions import Fraction as F
def exp_pos(x):
 assert 0<=x<41
 t=s=F(1)
 for n in range(1,161):
    t*=x/n;s+=t
 return s,s+t*x/161/(1-x/162)
def exp_range(x): 
 if x>=0:return exp_pos(x)
 a,b=exp_pos(-x)
 return 1/b,1/a
def logit_to_p(x):return x/(1+x)
p=F(43,24*43**4)**3
for k,l,h,floor,cap in [('before','1.1013295561405','1.1013295561426','1.35e-35','.01361'),('after','.9477874781337','.9477874781358','1.16e-35','.01170')]:
 lo=logit_to_p(p/(1-p)*exp_range(F(l)-38)[0])
 hi=logit_to_p(p/(1-p)*exp_range(F(h)+38)[1])
 assert lo>F(floor) and hi<F(cap)
 print(k,'certified odds bounds',floor,cap)
