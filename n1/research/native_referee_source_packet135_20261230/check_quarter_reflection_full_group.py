#!/usr/bin/env python3
# Exact literal U01 gammaSpin, chargeSpin and Symmetry.phase=1;
# QuarterMap spinT=(1−γσγρ)/sqrt(2), action on generator coefficients.
import sympy as s
I=s.I; eye=s.eye(4)
g=[s.Matrix(v) for v in [
[[0,0,0,-I],[0,0,-I,0],[0,I,0,0],[I,0,0,0]],
[[0,0,0,-1],[0,0,1,0],[0,1,0,0],[-1,0,0,0]],
[[0,0,-I,0],[0,0,0,I],[I,0,0,0],[0,-I,0,0]],
[[0,0,1,0],[0,0,0,1],[1,0,0,0],[0,1,0,0]]]]
C=s.Matrix([[0,-1,0,0],[1,0,0,0],[0,0,0,1],[0,0,-1,0]])
B=[C*x for x in g]
for a in range(4):
 assert B[a].conjugate()*B[a]==eye
 for b in range(a): assert B[a].conjugate()*B[b]==-B[b].conjugate()*B[a]
count=0; negative=[]
for rho in range(4):
 for sig in range(4):
  if rho==sig: continue
  # M=N/sqrt2, M^-1=P/sqrt2. Product q r q^-1 = conj(M^-1) Bν M
  N=eye-g[sig]*g[rho]; P=eye+g[sig]*g[rho]
  assert (P*N).applyfunc(s.expand)==2*eye
  for nu in range(4):
   pnu=sig if nu==rho else rho if nu==sig else nu
   sign=-1 if nu==sig else 1
   # M^-1 γν M = sν γpν, the corresponding vector sign.
   assert (P*g[nu]*N).applyfunc(s.expand)==2*sign*g[pnu]
   t=(P.conjugate()*B[nu]*N).applyfunc(s.expand)
   assert t==2*sign*B[pnu], (rho,sig,nu,t,2*sign*B[pnu])
   count+=1
   if sign<0: negative.append((rho,sig,nu))
  assert (N**4).applyfunc(s.expand)==-4*eye # (N/sqrt2)^4=-I
print('PASS exact quarter/reflection normalization:',count,'mixed relations; negative on',negative)
print('Proper lifts normalize reflection-parity group; q rν q^-1=par^[ν=σ] r_{swap(ρ,σ)ν}.')
# Two coordinate reflections equal central parity times quarter-square.
pairs=0
for mu in range(4):
 for nu in range(4):
  if mu==nu: continue
  # R_mu R_nu = conjugate(B_nu) B_mu in coefficients of a gluino; Q_{mu,nu}^2 = -gamma_nu gamma_mu.
  assert B[nu].conjugate()*B[mu] == g[nu]*g[mu]
  pairs+=1
print('PASS',pairs,'two-reflection relations r_mu r_nu = par q_(mu,nu)^2; full group is proper double cover plus one improper coset.')
