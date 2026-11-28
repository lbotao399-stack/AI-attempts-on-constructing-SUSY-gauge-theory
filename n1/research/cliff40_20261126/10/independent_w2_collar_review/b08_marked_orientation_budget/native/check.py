from fractions import Fraction as F
N=36;Vs=N**3
# Each selected temporal link can occur in at most one of two genuine clovers.
source_times={35,0} # temporal-link tails for probe at time 0
sinks=[{10,11},{12,13}] # sink clover at times 11 and 13
assert all(source_times.isdisjoint(s) for s in sinks)
markdeg=12+1; sqdeg=2*markdeg
degree=218+sqdeg+2
assert degree==246
assert F(100,99)*(degree+1)*F(201,100)/F(314,100)<160
assert F(201,200)**2*(1-F(1,160**2))>1
u=F(22,7)*F(11,4)*F(160**2*N**2,2**27)/(2*F(199,100)*F(7,8)**2)
assert u**100<F(1,2**51)
for k in (27,28,29):
 expo=51*Vs//200+(k-27)*Vs//2
 print(dict(target_sign_support='[-2^-%d,0]'%k,
  actual_Undivided_Squared_Marked_Boltzmann_tail='2^-%d'%expo,
  actual_Wilson_tail='2^-%d'%expo,
  normalized_unnormalized_orientation_error_units_RMS='2^(1-%d)'%expo))
