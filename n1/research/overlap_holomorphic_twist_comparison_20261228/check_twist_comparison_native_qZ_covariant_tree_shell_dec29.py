import sympy as s
I=s.I
sig=[s.Matrix([[0,1],[1,0]]),s.Matrix([[0,-I],[I,0]]),s.diag(1,-1)]
Z=s.zeros(2);Id=s.eye(2);J=s.Matrix([[0,1],[-1,0]])
gam=[Z.row_join(-I*a).col_join((I*a).row_join(Z)) for a in sig]+[Z.row_join(Id).col_join(Id.row_join(Z))]
Ci=s.diag(J,-J)
q,spin=1,2
v=[(g*Ci)[0,2] for g in gam]
print("v",v,"gamma(v)",sum((v[i]*gam[i] for i in range(4)),s.zeros(4))[q,spin])
n=s.symbols('n0:4');G=sum((n[i]*gam[i] for i in range(4)),s.zeros(4));V=sum((v[i]*gam[i] for i in range(4)),s.zeros(4));vn=sum(v[i]*n[i] for i in range(4))
def avg(p):
    z=0
    for ee,c in s.Poly(s.expand(p),n).terms():
        if any(x%2 for x in ee):continue
        d=sum(ee)//2;num=s.prod(s.factorial2(x-1) for x in ee)
        den=s.prod(4+2*k for k in range(d))
        z+=c*num/den
    return s.simplify(z)
hard=0;conn=0
for a in range(4):
 for b in range(a+1,4):
  K=-2*vn*gam[a]*gam[b]-v[a]*G*gam[b]-n[a]*V*gam[b]+v[b]*G*gam[a]+n[b]*V*gam[a]+4*vn*(n[a]*G*gam[b]-n[b]*G*gam[a])
  for mu in range(4):
   c=(gam[a]*gam[b]*gam[mu])[q,spin]
   hard+=avg(n[mu]*c*K[spin,spin])
   # contraction F A in units pi^-2 r^-3: -2(n_a v_b-n_b v_a)
   conn+=avg(n[mu]*c*(-2)*(n[a]*v[b]-n[b]*v[a]))
print("hard sphere mean",s.simplify(hard),"raw flux",s.simplify(-2*hard))
print("conn sphere mean",s.simplify(conn),"raw flux with color minus",s.simplify(2*conn))
print("sum",s.simplify(-2*hard+2*conn))
assert s.simplify(-2*hard)==-2
assert s.simplify(2*conn)==-6
assert s.simplify(-2*hard+2*conn)==-8
print('PASS')
