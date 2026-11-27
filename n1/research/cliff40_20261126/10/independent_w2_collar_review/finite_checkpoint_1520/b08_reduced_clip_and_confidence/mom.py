"""Conditional range-free exact median-of-means design."""
from fractions import Fraction as F
from math import comb
def tail(b):
 if not b%2: raise ValueError("use an odd number of independent groups")
 return sum(F(comb(b,k)*3**(b-k),4**b) for k in range((b+1)//2,b+1))
def groups(J=111,alpha=F(1,20)):
 return next(b for b in range(1,1000,2) if J*tail(b)<=alpha)
if __name__=="__main__":
 b=groups(); assert 111*tail(b)<=F(1,20)<111*tail(b-2)
 print("groups",b,"familywise",float(111*tail(b)),"sigma=1e-4 target=1e-4 trajectories per mass",b*4)
