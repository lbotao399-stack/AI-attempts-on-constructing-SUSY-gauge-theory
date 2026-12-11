# B08.5: translation dilutes a local trace-log without delocalized modes

Dec 11 01:12 UTC. The overlap operator, local marks, and thermal
law are unchanged. This is a conditional infrared supplier
criterion, not a proof of a density of states at the needed scale.

Let A be the physical Hermitian overlap operator (rescaled to
||A||<=1), on the periodic lattice with AP temporal spin structure.
Let expectation be for a translation-invariant original positive
law, and consider actual local covariant legs W_z centered at z.
Require W_z W_z*<=M_z, where M_z is the translate of a deterministic
positive scalar site mask, tensored by identity on internal
coordinates, with sum_z M_z=M I. For example covariant parallel
transports in the legs can vary with the links; only the stated
operator envelope must be valid. The translation group has V
centers. Temporal translation includes the AP spin seam; the
scalar masks commute with its compensating sign.
Assume W_z and A together transform covariantly under translation,
or work with the literal averaged observable over z.

Let s_j>0 be the true positive singular eigenvalues of |A|, counted
with all spin and color multiplicities, and set a=cM/V for c>=0.
Exclude protected zero eigenvalues and pay their source terms
separately. Then the fixed-center soft trace-log has the exact
upper
    E log det(I+c W_z* inv_+|A| 1_{(0,u]}(|A|) W_z)
        <= E sum_{0<s_j<=u} log(1+a/s_j).

On every field choose any orthonormal eigenbasis. The positive
rank-one expansion, followed by log-det subadditivity, bounds
the left integrand by
    sum_{0<s_j<=u} log(1+c ||W_z* psi_j||²/s_j).
Average translations z for this same field, apply concavity to each
j, and use V^{-1} sum_z ||W_z*psi_j||²<=M/V.
Then integrate the actual law. Degeneracies cause no covariance
assumption on the eigenbasis because the right side is spectral.
This controls a local trace-log even if individual ultrasoft
modes are maximally localized. It does not control the corresponding
linear inverse moment.

For the native counting function n(s)=# {j:0<s_j<=s},
the right hand side equals
    E n(u) log(1+a/u) + integral_0^u E n(s) a/[s(s+a)] ds
by nonnegative layer cake, without excluding sequences of deep
values. If the original mean count satisfies E n(s)<=C V s^alpha
for ALL s<=u and 0<a<=u, the bound has three regimes:
    alpha>1 : C_alpha V a u^(alpha-1),
    alpha=1 : C V a [1+log(u/a)],
    0<alpha<1 : C_alpha V a^alpha.
In particular a superlinear native count would make the shell
supplier small as u is lowered at fixed cM. If only a polynomial
floor is known, splitting the integral there retains a genuine
ultrasoft remainder; the count cannot be extrapolated beneath it.

For density-side averaging the actual factor r_z(U)^-2 can depend
on source position (e.g. near the collar). The unweighted estimate
does not bound such a correlated weight. On a verified native
slice where the weight has a deterministic upper, the bound holds
with that upper using the *original* translation-invariant
expectation, dropping the indicator only for the positive upper.
The remaining slice needs direct mark/collar analysis; replacing
its law by a translation average would change the question.

This complements the 00:42 Gram-event estimate: translation
uses genuine normalized mode mass and controls the position sum;
the native Gram-event estimate can still be stronger for selected
low modes or concentrated density variation. Neither proves the
needed original low count or the physical marked sign.
