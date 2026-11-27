# Native beta8 mass-cell certificate: localized resolvent and trace

Use the original #53 9862aa2a5fe6493ebf35960501100dab6570dc5f Wilson
stencil (ward_sample.py L23–43,46–64) and actual point-source projections
(L67–89), unpinned cut-off N6, normalized Haar and original AP seam.
Prior same-law certificate supplies |m|<=eta=1/41472, Z_+>10^-9224,
negative fraction<10^-494, |P|<10^5059, all |P O_j|<10^5062, and at
rho=6.8e-6 the Haar low-energy event prob<10^-14309. These assumptions
are already proved for this regulator, not from observed sample marks.

Let G={lambda_min W>eta+rho} and H=W+mI, where W is the native covariant
half-Laplacian with AP seam. At each G field H>=rhoI. Write D=H+iA
and D^-1=H^-1/2(I+i H^-1/2 A H^-1/2)^-1 H^-1/2; its real Hermitian
part is between zero and H^-1. Also Re D^-1 = D^-* H D^-1 >=
rho D^-* D^-1.

The finite positive diagonal heat-kernel bound needs no continuum or
coupling condition. Write W=4I−T/2 with T the sum of eight unitary
transport shifts. In the power series exp(-tW), operator norm of a
diagonal site block is at most the corresponding scalar random-walk
sum, by path triangle inequality (AP signs have norm one). For t>=T0,
W>=eta+rho and positive functional calculus give
e^-tW <= exp(-(eta+rho)(t−T0)) e^-T0 W as operators. Therefore every
site block of H^-1 has operator norm at most
 R=e^(eta T0)[ T0/V + G_scalar + h_scalar(T0)/rho ],
where G_scalar is the diagonal Green on constants-orthogonal subspace.
Use T0=32, e^x<=1/(1−x) for x=eta*T0, scalar gap 1/2 and
h_scalar(T0)<= [1+(V−1)/2^16]/V. Exact arithmetic yields R<117.

Thus ||D^-1 P_x||<=sqrt(R/rho), with P_x the full rank-12 source site
projector; NO factor V is charged to the local resolvent. The original
projector coefficient norm C=1412 then implies
 |O|<=M=5860000, |dO/dm|<=M/rho,
where O may already be a four-origin average, and no fit ratio is taken.
Globally (log P)'=(1/2)Re Tr D^-1 belongs to [0,6 V R]. Normalizing
the good-set vacuum cancels the mean score; the covariance bound from
range lengths gives |Cov(O,(log P)')|<=3 M V R. As G is frozen for the
whole mass interval, this yields Lipschitz L=M*(1/rho+3VR) for each
good-only normalized mark. Differentiation only uses uniformly
invertible finite matrix integrands and can be passed under good-set
integral. This does not assume a stationary sample has been obtained.

For either true signed or absolute normalized mark, deviation from
good-only normalized mark is <=
 T=(10^-23 + M*10^-26)/(1−10^-494).
Here the first term is the bad absolute marked integral and the second
is the correction in the normalization, both divided by the prior
Z_+ floor. Good and bad sets include the same law on both masses.
Pointwise Pf-zero conventions are irrelevant to integrals and direct
cofactors bound the bad marks without dividing by small Pf.
Any determinant or numerator built from two products of mark means
therefore varies between masses separated by h by at most
 4 M L h + 8 M T + 4 T².
The endpoint corrections use each good mean's |O|<=M, not an
assumed small physical mark.

Use localized_mass_cell.py for exact numeric bound verification. If and
only as a sufficient trigger a separate valid same-law center certificate
has |D|>4e-6, h<=4.8e-26 is guaranteed to preserve its sign. The analogous
bound holds for B. Relative to 4e-32 this gains about 1.2 million, still
requires on the order of 10^21 points for entire cap and is not practical.
If center margin is absent, or if its verified value is at/below the
tail-plus-derivative budget, report UNKNOWN. The archived 8e-6 scale is
illustrative only: not a same-law center value, denominator margin,
marked Ward crossing, or cutoff-uniform result.
