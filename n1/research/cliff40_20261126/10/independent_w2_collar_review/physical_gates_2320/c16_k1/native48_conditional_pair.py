from fractions import Fraction as R
from math import factorial,comb
import json
def moment(i):
    if i%2: return R(0)
    j=i//2
    return R(factorial(2*j),4**j*factorial(j)*factorial(j+1))
def eval_pair(sigma,n=48,m=24):
    result=sum(R(7**i,factorial(i))*sum(
        sum(R(comb(j,l)*50**(j-l)*(sigma*14)**l,4**j*factorial(j)*factorial(j+1))*moment(i+l)
            for l in range(j+1))
        for j in range(m+1)) for i in range(n+1))
    tail=R(3**15*7**(n+1),factorial(n+1))+R(2*3**7*16**(m+1),factorial(m+1)*factorial(m+2))
    return (result-tail,result+tail)
p=eval_pair(1); n=eval_pair(-1)
assert p[0]>n[1]>0
ratio=n[0]/p[1],n[1]/p[0]
assert R(285,1000)<ratio[0]<=ratio[1]<R(286,1000)
print(json.dumps({"plus":[float(x) for x in p],"minus":[float(x) for x in n],"negative_to_positive":[float(x) for x in ratio],"reverse":[float(1/x) for x in ratio[::-1]],"rigorous_ratio_bracket":["285/1000","286/1000"]},indent=2))
