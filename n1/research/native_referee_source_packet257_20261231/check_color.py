import sympy as s
I=s.I
pauli=[s.Matrix([[0,1],[1,0]]),s.Matrix([[0,-I],[I,0]]),s.diag(1,-1)]
T=[-I*p/2 for p in pauli]
for a in range(3):
 for b in range(3):
  rhs=s.zeros(2)
  for c in range(3): rhs+=s.LeviCivita(a,b,c)*T[c]
  assert (T[a]*T[b]-T[b]*T[a]-rhs).applyfunc(s.simplify)==s.zeros(2)
for a in range(3):
 for c in range(3):
  assert s.simplify(s.re(s.trace(I*pauli[c]*T[a]))-int(a==c))==0
A=T[0]*T[1]-T[1]*T[0]
assert s.simplify(s.re(s.trace(I*pauli[2]*A)))==1
assert all(s.simplify(s.re(s.trace(I*pauli[c]*A)))==0 for c in (0,1))
print('PASS9 commutators; PASS9 color extraction; PASS3 specific ordered two-strength test')
