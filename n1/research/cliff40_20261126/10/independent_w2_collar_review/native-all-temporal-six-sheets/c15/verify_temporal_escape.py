from pathlib import Path
from fractions import Fraction as F
from hashlib import sha256
from math import factorial
p=Path(__file__).resolve().parent
f=p/'radial540.py'
assert sha256(f.read_bytes()).hexdigest()=='4facbc13771fc831299bfe6a8fb44ad1bf1c1ee0f2e42a603223401fe8cd5b7b'
d={'__file__':str(f)};exec(compile(f.read_bytes(),str(f),'exec'),d)
Q,up,dn,exp_int=(d[k] for k in ('Q','up','dn','exp_int'))
def ex(x,b):return F(exp_int((up if b else dn)(x),b),Q)
def sin(x,b):return sum((-1)**i*x**(2*i+1)/factorial(2*i+1) for i in range(5 if b else 4))
assert 2*sin(F(201,2000),False)>F(1,5)
assert 48+8*F(2592,1295)<65
inn=out=0
for j in range(400):
 a,b=F(j,1000),F(j+1,1000)
 if j<201:inn+=up(sin(b,True)**2*ex(-65*a,True))
 else:out+=dn(sin(a,False)**2*ex(-65*b,False))
c=F(out,out+inn)
escape=(1-(1-c)**8)/F(1023,1000)
assert c>F(17,100000) and escape>F(13,10000)
print('PASS old dual .20 support mass escape, local radial floor and eight simultaneous outside',float(c),float(escape))
