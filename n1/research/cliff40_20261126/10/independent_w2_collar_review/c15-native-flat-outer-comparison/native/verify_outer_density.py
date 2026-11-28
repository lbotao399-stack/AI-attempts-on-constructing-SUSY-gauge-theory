from pathlib import Path
exec(compile(Path(__file__).with_name("geometry.py").read_text(),"geometry.py","exec"))
freq=Counter()
for x,a,b in ((x,a,b) for x in X for a in range(4) for b in range(a+1,4)):
    fs={(x,a),(step(x,a),b),(step(x,b),a),(x,b)}
    if fs&I:freq.update(fs&R)
n=Counter(freq[e] for e in R)
assert n=={1:384,2:1024,3:768}
g=F(4726,10000);q=F(139,1000);r=F(305,100000)
d=2+2*q;h=16+24*q
M=48+(32+24*(2*q+q*q))/(2*g)+d*h/(2*g*g)
assert M<F(188011,1000)
def ehi(x,n=60):
    t=s=F(1)
    for k in range(1,n+1): t*=x/k;s+=t
    return s+t*x/(n+1)/(1-x/(n+2))
B=F(0)
for k,v in n.items():
    a=8*(k+(6-k)*3*r)+h/(2*g)
    b=M/2+a*a/6
    B+=v*F(3,5)*(ehi(b*r*r)-1)
A=len(R)*M*F(3,5)*r*r/2
assert A<F(1142,1000) and B<F(4158,1000)
assert ehi(A+B)<201
assert F(1013,1000)*ehi(A+B)<204
print("true frozen-cap Wilson incidence histogram", sorted(n.items()))
print("directed all-cap radial ratio exp(-A)..exp(B)",float(A),float(B))
print("unobserved outer Poincare comparison factor",float(ehi(A+B)),"<201; measured <204")

