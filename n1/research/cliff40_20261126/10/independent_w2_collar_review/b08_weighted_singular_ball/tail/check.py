from fractions import Fraction as F
N=36;V=N**4;Vs=N**3;s=F(1,2**54)
G=F(N*N,8*V)*sum(F((2*k+1)**4-(2*k-1)**4,k*k) for k in range(1,N//2+1))
assert G<2 and s<F(1,32*V) and s*F(N*N,8)<F(7,16)
assert 8*N**5*s<F(1,4)
# Approximation degree 360+24; P_nonnegative(cos θ) sin² θ has trig degree ≤386.
deg=384
# h to θ length ≤ 4h, π>3. true/truncated normalizer factor ≤2.
assert F(8*(2*(deg+2)+1),3) < 2080
C=2080
p2=C*C*8*N**5*s
assert p2< F(1,8), (float(p2))
assert (3*Vs)//2==69984
print(dict(Green_diag_bound=float(G),base_s='2^-54',union_conditional_probability_ceiling_sq=float(p2),
  weighted_lower_tail='2^-69984',laws=['original positive oriented Pf at m=0','unregularized e_{r-1} cofactor-square norm']))
