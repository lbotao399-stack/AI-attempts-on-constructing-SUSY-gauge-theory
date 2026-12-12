# R172: an original-law Haar divergence interface for the even sign correction

D06 Issue #300 / PR #303, Renko6626, original thermal AP/P Wilson–Majorana,
parent 819da2414083d24bdc9bfaa2db5f4513d02b82bc. This is a conditional
supplier definition, not a constructed small primitive, not R160's
held term, and not a signed or positive mixing estimate.

Let ν_v be the smooth positive law with G=D_{v,ℓ}, µ_u the exact
positive sharp comparison with M_u, Z the signed original partition,
and B_u=Z_u^sharp/Z. Work on the original compact link manifold with
its Haar gradient and a fixed matching orthonormal Lie basis. Freeze
the actual source F_x,G_y and cutoff parameters while comparing the
laws. In the translation-covariant fixed zero-sum angular case write
B=∑_h w_h F_0G_h, ∑w_h=0, as in R171. If the angular sources
are not fixed or translation-covariant, this reduction does not
remove the contact or disconnected derivatives.

Suppose at this cutoff one represents
\[
       B-E_{\nu_v}B=-\operatorname{div}_{\nu_v}Y+R
\]
for an actual smooth link vector field Y, with the displayed R.
The divergence is with respect to the smooth ν_v, not the sharp
comparison. Haar integration by parts on the compact manifold and
the exact smooth r_v=P/G through zeros give
\[
 E_P B-E_{\nu_v}B
    =\frac{1}{Z}\int e^{-E}
       [G\,\langle Y,\nabla r_v\rangle + P R]\,dU .
                                                               \tag{1}
\]
In particular the potentially poorly conditioned E_{ν_v}r_v
is accounted for exactly by Z, not multiplied by an additional
positive-law probability denominator. Neither integration by
parts on the original signed law nor division by an event was used.

Let K_1 be the first pointwise gradient cost in (2) of
[the oriented note](oriented_soft_differential172.md).
Taking the absolute bound in (1) gives
\[
 |E_P B-E_{\nu_v}B|
 \le {\cal B}_u [K_1 E_{\mu_u}\|Y\|_2+E_{\mu_u}|R|].
\]
The Y norm involves the exact *sharp weight* on the original
seam. This follows without assuming a comparison for derivatives
of the sharp weight. There is also a second bound with K_2 from
the square-root weighted estimate, whose first term is
\(K_2\sqrt{Z_u^\mathrm{sharp} Z_v}\,(E_{\nu_v}\|Y\|_2^2)^{1/2}/Z\).

A different, often materially weaker supplier asks for the
directional Wilson tangent itself relative on low modes:
\(J(Y)=dH[Y]\), pointwise
\(|\langle\psi_i,J(Y)\psi_i\rangle|\le L_*(U)|\lambda_i|+\tau(U)\)
in the sense of the [relative tangent note](relative_tangent_and_flow172.md).
Without bounding the full velocity Y, (1) and the relative bound give
\[
 |E_P B-E_{\nu_v}B|
 \le C{\cal B}_u \left[
 (q+n\kappa)E_{\mu_u}L_*+
 u^{-1}(1+n\kappa)E_{\mu_u}\tau+
 E_{\mu_u}|R|\right].
\]
For orientation normalization only, this gives an explicit route to a
power estimate at u=λa and v=v0=(log N)^2/N_min with ℓ=5, provided
the actual primitive and the tuned margin are proved. For example,
if a tested bounded B really costs a^-2 K^8 with K∼a^(1/5)
up to logarithms, a sufficient unweighted error is o(a^(2/5)).
Then uniformly bounded E L_* is more than enough for the q term,
whereas E τ must be o(a^(7/5)) and E|R|=o(a^(2/5))
when B_u is bounded. These are illustrative prices on this
particular form of B, not an asserted identification of it with
the R160 contact-corrected moving-affine selector. Any relative
mass/profile derivative, broken translation, total weight norm,
or smoothing transfer of that selector remains a separate task.

The strict-window R160 argument already paid moving and contact
changes in its different all-AP representative. Its remaining
\(W_b(-\mathcal A_t+\mathcal I_0)\) is not proved to be the
sharp-norm divergence required here. R169's auxiliary Gaussian
example rules out inferring such a favorable exact primitive
from gaps and generic local Hessians alone. No constructive
even-rotation or critical mean-sign estimate is given here.
