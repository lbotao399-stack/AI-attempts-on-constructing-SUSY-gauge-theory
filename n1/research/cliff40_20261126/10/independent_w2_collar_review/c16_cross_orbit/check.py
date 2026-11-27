from fractions import Fraction as F
G=range(8)
def h(k,g): return (-1)**(bin(k&g).count("1"))
def transform(x):return [sum(h(k,g)*x[g] for g in G) for k in G]
a=[5,2,-1,0,3,1,-2,4];b=[0,1,2,-3,0,4,-1,2]
assert transform(a)==[12,-2,10,12,0,6,6,-4]
for x in (a,b,[-c for c in b]):
    X=transform(x)
    assert [F(y,8) for y in transform(X)]==x
    for k in G:
        for l in G:
            value=F(sum(h(k,g)*x[g^j]*h(l,j) for g in G for j in G),8)
            assert value==(X[k] if k==l else 0)
assert transform([-x for x in b])==[-x for x in transform(b)]
p=[1,0,2,1,0,-1,1,2];q=[0,-2,1,2,3,0,1,0]
assert [F(x*y,8) for x,y in zip(transform(p),transform(q))]==[
 F(sum(h(k,g)*h(k,j)*(p[g]+q[j])**2-h(k,g)*h(k,j)*(p[g]-q[j])**2 for g in G for j in G),32) for k in G]
print('PASS exact same-orbit signs, cross-orbit character selection, skew transpose, contact-free polarization')
print('cross a,b Walsh:',transform(a),transform(b))
