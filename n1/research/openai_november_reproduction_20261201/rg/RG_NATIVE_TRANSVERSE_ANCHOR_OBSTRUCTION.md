# Exterior anchor recursion has transverse slow modes on the original Wilson geometry

This is a deterministic obstruction to closing the predictable term in RG_NATIVE_TWO_PETAL_CONDITIONAL.md simply by repeatedly substituting Wilson staple anchors. It does **not** assert slow mixing of the signed AP measure or of a genuine blocked dynamics, and it does not omit the native Pfaffian in any covariance comparison.

Use one four-dimensional periodic gauge lattice with side \(N\ge36\), the original Wilson staples, and \(F_\ell(U)=S_\ell/|S_\ell|\), wherever \(S_\ell=\sum_i S_{\ell,i}\ne0\). The six oriented staples for \(\ell\) have the same gauge endpoints as \(U_\ell\); hence \(F\) is gauge-equivariant. \(\beta\) does not change its anchor. Work in one Cartan and write exactly \(U_1(x)=\exp(i\theta_{x_2}\sigma_3)\), other links identity. The simultaneous anchor map preserves this restricted class, with
\[
 \theta'_s=\arg\big(4e^{i\theta_s}+e^{i\theta_{s-1}}+e^{i\theta_{s+1}}\big).
\]
Indeed four staples copy the link's present angle, and the \(\pm2\) staples use neighbor layers. A direction-2 link sees two opposite angle differences from its \(\pm1\) staples and the other four are identity, so its anchor stays identity. For directions 3 and 4 all staples are identity. The modulus in the displayed expression is at least \(2\) globally. In an identity angular chart the real angles map into their initial range, since the displayed vector is a positive combination of unit vectors in a common half-plane. In particular these statements use actual staple endpoints, not untracked curvature redefinitions.

On general link cochains \(A\), for each root color write oriented lattice coboundary \((dA)_{\mu\nu}=\nabla_\mu^+ A_\nu-\nabla_\nu^+ A_\mu\), with the unweighted real cochain adjoint. The first differential of \(F\) at the flat field is \(I-d^*d/6\). For each \(\mu,\nu\) the sum of the two staple-angle deviations from \(A_\mu\) is \(\nabla_\nu^-\nabla_\nu^+ A_\mu-\nabla_\nu^-\nabla_\mu^+ A_\nu\); summing gives the result. Gauge directions \(\operatorname{ran}d_0\) are exactly preserved at first order, as required by equivariance, but gauge quotient does not remove the near-unit eigenvalues: on the transverse character \(A_1(x)=\cos(2\pi x_2/N)\), other components zero, the eigenvalue is
\[
 r_N=1-\tfrac23\sin^2(\pi/N).
\]
This mode has nonzero plaquette curvature. More generally the transverse symbol of \(d^*d\) is \(4\sum_\mu \sin^2(p_\mu/2)\); undamped simultaneous recomputation is not even globally linearly nonexpansive, e.g. at \(p=(\pi,\pi,\pi,\pi)\) on even \(N\) its transverse eigenvalue is \(-5/3\). Underrelaxing by a fixed \(0<\alpha\le3/4\) controls those modes but leaves the long-wave obstruction \(1-\alpha (1-r_N)\).

## The actual exterior pair sees this mode

Pick the opposite \(\pm2\) staples of the direction-1 pivot. Their middle links lie in layers \(s-1,s+1\) and do not share a Wilson plaquette. Let \(H_{\rm anchor}\) be exactly the predictable loop \(\tfrac12\Re\operatorname{tr}(S_+^{\rm anchor}(S_-^{\rm anchor})^\dagger)\) from the two-petal conditional packet, with unvaried side links still the identity. It is
\[
 H_{{\rm anchor},s}=\cos(\theta'_{s+1}-\theta'_{s-1}) .
\]
Thus its nonnegative defect has nonzero native quadratic response on the transverse wave. For \(\theta_s=\varepsilon a_s\), \(a_s=\cos(2\pi s/N)\), let \(\theta^{(j)}\) be \(j\) simultaneous anchor updates, and sum over \(s\) (the remaining coordinate-volume factor is fixed and cancels). At fixed \(N,j\),
\[
 \lim_{\varepsilon\to0}\frac{\sum_s[1-H_{\mathrm{anchor},s}(\theta^{(j)})]}{\sum_s[1-H_{\mathrm{anchor},s}(\theta)]}
 =r_N^{2j};
\]
the same ratio holds for the sum of the native mismatch \(D_s=\sum_{i<j}|S_i-S_j|^2\). In the latter case the quadratic coefficient at any profile is
\[
 4(a_{s+1}-a_s)^2+4(a_{s-1}-a_s)^2+(a_{s+1}-a_{s-1})^2.
\]
For the anchor loop its coefficient is \(\tfrac12 r_N^2(a_{s+1}-a_{s-1})^2\), nonzero for the stated wave. Both ratios follow by differentiating the same original group formulas, then using homogeneity of their quadratic leading terms. The lower bound \(r_N^{2j}\ge1-4\pi^2 j/(3N^2)\) uses Bernoulli's inequality. It rules out a contraction bounded strictly below one independent of cutoff, or removal of a fixed fraction in any deterministic polylogarithmic number of sweeps, even on arbitrarily small curvature. For fixed \(N,j\) the fields can lie arbitrarily close to the original AP flat point and retain its oriented Pfaffian; no claim that arbitrary all-completions are positive is needed for this obstruction.

To relate the obstruction to the exact signed near-pole split: actual two-petal conditional perturbation theory still retains the same positive good conditional law tilted by the full native \(p\), all explicit Pfaffian gradient/Hessian terms, and the original absolute bad-cofactor budget. Its leading predictable term is the displayed anchor loop, not a covariance evaluated in a Gibbs law pushed forward by \(F\). The result only blocks trying to remove that term by a deterministic Wilson re-anchoring contraction. It leaves its actual connected onsite covariance, genuine probabilistic screening, and possible coarse transverse treatment open. It suggests separating the multiscale transverse term explicitly, instead of iterating a local conditional estimate and multiplying spurious cutoff-independent gains.

The adjacent exact integer checker verifies the signed cochain/staple identity and the restricted mismatch quadratic formulas; plane-wave and high-frequency eigenvalues follow algebraically from the stated symbol. No physical Ward sign, unrestricted covariance or score change.

## Quantitative linearized coarse split for the total mismatch

At flat, denote \(L=d^*d\) and orient each plaquette once in \(\|dA\|^2\). At \(U_\ell=\exp(i\varepsilon A_\ell)\) (in any fixed unit Cartan normalization), the coefficient of \(\varepsilon^2\) in the *total* \(D\) is
\[
 {\cal D}(A)=24\,\|dA\|^2-\|L A\|^2
            =\langle A,L(24-L)A\rangle .
\]
One proof uses \(D_\ell=2n A_\ell-A_\ell^2-|F_\ell|^2\) from RG_NATIVE_EXTERIOR_STAPLE_MISMATCH.md: each rooted face chord contributes \(A_\ell\)'s quadratic coefficient \(|dA|^2/2\), each unoriented 4d plaquette is incident to four links, and \(F_\ell'=-(LA)_\ell\). This comparison is in the exact original Wilson geometric normalization. The same proof applies separately to each of the three color tangent directions at flat. Since \(0\le L\le16\), it follows that
\[
 8\|dA\|^2\ \le {\cal D}(A)\ \le24\|dA\|^2 .
\]
So on the gauge quotient the exterior mismatch is uniformly comparable to the Wilson curvature quadratic form, *not* a higher-gradient observable. On the gapped band \(L\ge\lambda_0>0\), a half-relaxed anchor has derivative \(I-L/12\) with \({\cal D}\)-norm contraction at most \(\max(1-\lambda_0/12,1/3)\). The lower band has to be kept as a coarse transverse variable. This is a linearized diagnostic for a same-trajectory multiscale treatment, not an a priori estimate of actual interacting band mass.
