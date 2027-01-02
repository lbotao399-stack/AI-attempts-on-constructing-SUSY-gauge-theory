# Lower-bound refinement of the actual finite heat reflection cone

The following is an exact mathematical refinement of the existing Reflect/Cone and Reflect/Paint proof. It gives a candidate route to a strictly positive finite partition at a prescribed mass (a stronger conclusion than nonnegativity), but the uncrossed half amplitude must be checked; no claim that it is nonzero on the selected interacting sequence.

Let K be the actual Cloud U S D of Reflect/Cone.lean (closure of finite Faced sums of homogeneous tiles with nonnegative real coefficients). It is a closed convex cone and a multiplicative monoid with 1; the latter is exactly rain_mul, using the actual reflection twist of S. If F is the actual bounded even positive-half CBox then G=opposite U F+direct F. By attendsCone with A=0, e^(sG) belongs to K for s>=0. For any A in K and t>=0 the Dyson formula in the SAME bounded continuous operator algebra is

 e^(t(G+A)) = e^(tG) +
 Σ_(n>=1) ∫_(0<s1<...<sn<t)
 e^((t−sn)G) A e^((sn−s_(n−1))G) ... A e^(s1 G) ds.

Every integrand in each ordered simplex belongs to K by its actual multiplication property. Each integral belongs to K by closed convex cone and positive Riemann approximation; the absolute convergence of the series is bounded by e^(t||G||)(t||A||)^n/n!. Therefore

 e^(t(G+A))−e^(tG) ∈ K.

No positivity in the ordinary Hermitian operator order is asserted: this is positivity in the *reflection cone*. Consequently multiplying this difference by any actual cone factors (seed, real reflected-half onsite mass mark, scalar crossing/glue factors) keeps it in K, in the original multiplication order. Applying exactly Paint.cloud_pos with the actual cut and occupied bra then gives a scalar lower bound by the term in which only the crossing heat generator A is deleted. The separate half heat factors and the identical physical seed, mass and gauge weights remain. This is a lower bound on the full heat partition only, not an identity for its Schwinger functions.

The actual original Reflect/Pad.waking decomposition of the Wilson generator has precisely this G+A with A a sum of the two positive crossing tile arrays from enter_pos/exit_pos (including both AP crossing planes). The fixed-pair seed R is the separate-half exponential in Reflect/Initial and the direct fixed-C source of ACTUAL_FIXED_PAIR_RAW_HEAT_RP. The real mass insertion is the product of the two even half exponentials with the common exp(6mN⁴) factor. Thus the cone inequality applies without introducing a different heat parameter or any physical-gap premise.

A similar scalar subtraction is available for a positive-type convolution crossing cutoff c=f*f with the actual invariant real f. On a crossing term c(gh^-1)=〈f_g,f_h〉 in its original Haar feature space, split f_g into its constant mean and its orthogonal complement. The constant contribution is (∫f)^2=∫c>0; the remainder is itself a positive reflection Gram kernel. This must be applied only to actual crossing variables and true reflected holonomies, not same-half factors or an arbitrary fixed plateau cutoff whose positive-type proof is not given. The scalar crossing Wilson exponential has the analogous constant term from its genuine positive-type crossing trace decomposition. In either case the cone lower bound can retain the complete crossing gauge law or further lower it by such verified constant terms.

Strict positivity at the actual mass would follow if one proves a nonzero physical uncrossed half-amplitude integral (with its exact mass seed, common Haar paths and AP spin convention) on a positive-measure set of shared boundary fields. Nonzero integrand at one field alone does NOT suffice for this integral when its sign or phase can vary. Positive heat in the usual Hilbert order also does not prove this overlap between different half vectors. This remaining exact half-amplitude problem is separate from the signed spectral region lemma and the finite real mass polynomial. No claim of strict replay or score.
