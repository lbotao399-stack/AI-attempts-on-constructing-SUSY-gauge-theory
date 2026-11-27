# Native two-link Haar separator is not a product of its marginals

Use original #53 9862aa2a5fe6493ebf35960501100dab6570dc5f,
ward_ensemble/ward_sample.py native positive temporal hop and polarizations.
On the N6 periodic gauge lattice choose parallel axis-0 links at (0,0,0,0)
and (0,1,0,0), both nonwrap, disjoint endpoints. Freeze all other SU(2)
links at I. The two varied unit quaternions q,r share exactly one 01
plaquette, which has scalar q·r (the reverse orientation conjugates but
does not change the scalar). Five other plaquettes touch each link.
Hence the actual conditional beta8 gauge density relative Haar² is
unnormalized W=e^-88 exp(40(q0+r0)+8 q·r), and 0<W<=1.

Select in each native Wick bond the entry from source spin0 color0 to
sink spin3 color0, with original skew matrix K=C D. It is -R00 where
R=Ad(q), so the product of these two coefficient factors is R00(q)R00(r).
These are two declared bond factors, not all terms of the full Pf or
a physical Ward mark. With standard Hamilton q ordered (w,x,y,z), write
R00=2(q0²+q1²)-1. Unweighted Haar E R00=0. Exact one-link moments
E(q_i² R00)=(1,1,-1,-1)_i/12, off-diagonal E(q_i q_j R00)=0. It follows
that E_Haar²[R00(q)R00(r)(q·r)²]=1/36, whereas the product of
unweighted one-link means is zero. This is a concrete shared-action
coefficient that cannot be recovered by simple marginal contraction.

There is also strict nonfactorization for the actual interacting
conditional normalized marginals, not only the unweighted Taylor term.
Let mu=E_W R00(q)=E_W R00(r), F=R00−mu; symmetry gives shared marginal
mean. Expand exp(8 q·r); each term of the unnormalized covariance is
e^-88 (8^n/n!) sum_{|alpha|=n} multinomial(n;alpha)
[∫ e^(40q0) F(q) q^alpha dH]^2, nonnegative. The n=2 term contains
32 times the sum of the four squared entries A_i=∫e^(40q0)F q_i².
Express F=∑_i c_i q_i² with c=(1−mu,1−mu,−1−mu,−1−mu), ||c||²<=16.
Thus ∑ A_i² >= (∫ e^(40q0) F²)^2/16 >= (1/3)²/16 by q0-evenness and
cosh>=1, since E_Haar R00²=1/3, E_Haar R00=0. Local conditional
normalizer <=1. Therefore Cov_W(R00(q),R00(r)) >= (2/9)e^-88 >
(2/9)10^-44 (e²<10). Same covariance for the two minus-signed entries.
This supplies (deliberately crude) strict correlation, not its measured
value or a bound for general spectators.

For any actual |F(q)F(r)|<=4, the absolute covariance-numerator error
truncating shared exp(8q·r) after degree 200 is <=
4 e^-8 (8^201/201!)/(1−8/202) < 10^-190 by exact rationals.
The factor e^80 from the two single-link tilts was included. This is
an absolute error on unnormalized coefficient integral, not a
claim of 190 decimal relative accuracy of a normalized quantity.
Replay: python3 two_link_separator.py. No sampled fields or global
integrals; only exact Haar moments and integer checks.
