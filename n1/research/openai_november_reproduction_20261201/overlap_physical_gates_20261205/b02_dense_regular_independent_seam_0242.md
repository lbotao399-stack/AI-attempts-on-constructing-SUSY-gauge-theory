# B02: dense spatially varying seam fluctuations and the original canonical cap

Start with a fixed regular-cap comparison. The quantitative upgrade below removes this extra cutoff in the stated Cartan exterior and also allows adjacent spatial variables under the pinned-neighbor condition.

Use the independent full-SU(2) temporal seam links and Cartan exterior of the companion 02:42 note. Select K non-neighboring seam sites, with no restriction beyond spatial packing \(K\le C N^3\). Now restrict each *actual* Haar link independently to a common fixed smaller cap \(|\log V_i|\le r_0\), with \(r_0>0\) sufficiently small for the uniform anchored relative-resolvent inverse to exist. This is a fixed regular cap, not an N-dependent thin tube, and retains the natural thermal scale there. The measure is still the exact local Wilson–Haar–collar times native Pfaffian on this domain, physical \(M=1\), AP signs, and \(\beta=4\log N\). We do not estimate the excluded complement in the larger canonical collar or the ambient gauge law.

## Localize the common holonomy at the opposite cut

Use a time-slice constant physical gauge transform equal to \(W_0(\theta)\) on the interval starting after the variable seam and ending at the opposite cut, and identity on the other half. Since spatial links commute with \(W_0\), they are unchanged. The original variable link \(V_iW_0\) becomes exactly \(V_i\), the actual AP hopping sign at that seam stays as before, and the common Cartan holonomy moves to the opposite cut. Thus Hermitian Wilson stencil changes from the independent variables are supported only at the variable seam and are *identical* for all \(\theta\); the common holonomy is supported macroscopically far away. This is a physical gauge transformation, not removal of an AP sign. The gauge-invariant equal-time marked bilinears and their reflected copies are unchanged as functionals.

Let \(W_t=e^{-a d(t,\mathrm{variable\ seam})}\), let \(S_0^\theta\) be the actual flat microscopic inverse after this relocation, \(G_\theta=W_t S_0^\theta W_t\), and write \(D_\xi^\theta-D_0^\theta=W_t K_\theta W_t\). The previous bounded \(G_\theta\) and \(O(r_0)\) bound on \(K_\theta\) hold uniformly. In fact
\[
 \|G_\theta-G_0\|_1\le C,\qquad
 \|K_\theta-K_0\|_1\le C N^{C}e^{-cN}.
\]
For the first estimate, spatial Fourier diagonalizes both references. In the time arc about the variable seam and away from the remote cut, local rephasing for the *same* AP sign in both references leaves only image winding contributions in their difference. Each charged spatial momentum block then has time entries \(C e^{-c N\delta(q)}\) for the difference, by the exact AP charged time image formula and \(\delta(q)=\min(1,\operatorname{dist}(q,0))\); near zero the charged shift gives \(N\delta(q)\ge c_\omega\), so the geometric image sums are uniformly bounded. The neutral color difference is exactly zero. If a time lies outside this arc, the corresponding anchor gives exponential suppression, and all flat-reference time entries are uniformly bounded as proved in the companion. The trace norm for each spatial block is therefore bounded by the sum of the absolute doubly anchored entries, at most \(C(e^{-cN\delta(q)}+e^{-cN})\), since the time weights have bounded \(\ell^1\) norm. Summing spatial modes gives the asserted trace-class estimate; singular vectors can always be chosen as spatial plane waves with normalized time/spin/color profiles.

For the second estimate use the exact difference of differences of imaginary-axis sign resolvents. In every term there is one stencil perturbation on the variable seam and one on the remote cut separated by a Wilson resolvent, which supplies \(e^{-cN}\) from the fixed Wilson gap and Combes–Thomas. Explicitly \(R_{\theta,\xi}-R_{\theta,0}=-R_{\theta,\xi}X R_{\theta,0}\) with X the same variable-seam perturbation for all \(\theta\); subtract the \(\theta=0\) identity and expand each outer resolvent difference by its remote perturbation. Apply the outside \(W_t^{-1}\) anchors by choosing \(a\) smaller than the fixed Combes–Thomas exponent; the endpoint losses at the remote cut leave a strict exponential. The ranks of each changing stencil are \(O(N^3)\) so trace norms cost at worst a fixed power of N, absorbed by exponential decay. The u-integral converges with at least three resolvent factors. This uses literal gapped endpoint fields throughout and imposes no reflection pointwise factorization.

## Local physical conditional moments and thermal plane-wave estimate

Let \(\nu_0\) be the true normalized product-Wilson/collar times oriented-Pf **defect** law at \(\theta=0\), on the chosen smaller caps. Its one-site conditionals obey
\[
 \mathbb E_{\nu_0}|\xi_i|^2\le C/\beta
\]
uniformly in all other patch values. Indeed changing only \(V_i\) from identity has time-anchored sign-kernel change of trace norm \(O(|\xi_i|)\), by the exact fixed-gap endpoint resolvent and fixed rank of a literal link change, independent of the other links. Since all reduced matrices \(I+K G_0\) in the regular cap are uniformly invertible, the single-site Pf ratio is bounded above and below by fixed positive constants. The actual conditional gauge loss is the one-site Wilson action \(6(1-\Re V_i)\), due to disjoint touching plaquettes; the conditional Gaussian moment follows. No independence of the true Pf-weighted link variables is needed.

For any unit normalized spatial plane wave times a time/spin/color vector \(u\), we have
\[
 \mathbb E_{\nu_0}\|K_\theta u\|^2\le C/\beta,
\]
uniformly in \(\theta,u,K,N\); every such vector has spatial amplitude \(N^{-3/2}\). Use the exact native endpoint identity under the sign-resolvent integral with \(W_t^{-1}R_{\theta,\xi}\Delta H R_{\theta,0}W_t^{-1}\), where \(\Delta H\) is the literal temporal-link stencil difference. The right free \(P_{\rm seam}R_{\theta,0}W_t^{-1}\) preserves spatial momentum and has uniformly bounded operator norm with its usual integrable resolvent factor. Its spin/color temporal amplitudes on the perturbed seam sites have squared norm spatially distributed as \(N^{-3}\). The disjoint endpoint support of the individual finite-rank \(\Delta H_i\) then costs \(\sum_i |\xi_i|^2/N^3\) in squared norm inside the integral. The left endpoint resolvent is controlled in weighted op norm even at a nonflat \(\xi\), and Minkowski plus the preceding site moments give at most \(C K/(\beta N^3)\le C/\beta\). No small estimate on the maximum of the native sampled \(|\xi_i|\) is used.

## True joint angular weight and true marked Gram

Let \({\cal R}_\theta(\xi)=p(\theta,\xi)/p_0(\theta)\) be the positive original relative Pfaffian on the regular cap. The trace-log Lipschitz estimate between \(I+K_\theta G_\theta\) and \(I+K_0G_0\) holds because both perturbations have norm \(<1/2\). The relative operator difference splits into \((K_\theta-K_0)G_\theta+K_0(G_\theta-G_0)\). It has trace norm bounded uniformly by a constant on the chart, and expected at most \(C/\sqrt\beta\) under \(\nu_0\): expand the latter trace-class factor in its singular vectors, each plane wave in space, and use the displayed thermal estimate with Cauchy–Schwarz and the uniform summed singular value bound. Hence \(\log({\cal R}_\theta/{\cal R}_0)\) is uniformly bounded and its \(L^1(\nu_0)\) is \(O(\beta^{-1/2})\), uniformly in \(\theta\). Exponentiating and normalizing then show total-variation error \(O(\beta^{-1/2})\) between the true original joint \(\theta,\xi\) law and the product of the **flat native Pf-weighted** Haar angle law with the **true**, not independent, normalized defect law \(\nu_0\). The reference comparison keeps exact original positive Pf factors; it does not assert that the whole Pf drift is small when K is dense.

For the original marked probes, each normalized external spatial Fourier leg \(f\) on a fixed time slice gives \(W_t S_0^\theta f\) with bounded norm and a single spatial momentum, uniformly in the charged/gauge-projection choices; use the exact temporal Fourier pole estimate. In the exact covariance change
\[
 S_\xi^\theta-S_0^\theta
 =-S_0^\theta W_t (I+K_\theta G_\theta)^{-1}K_\theta W_t S_0^\theta,
\]
placing the rightmost perturbation on that plane wave gives \(L^1(\nu_0)\) change \(O(\beta^{-1/2})\) for each marked covariance. All marked entries are uniformly bounded at every point of the regular cap, since the time-slice anchor-to-anchor inverse of the flat reference is bounded and the relative inverse is \(O(1)\). Thus the finite literal Gaussian Wick products, including same-half contractions if present in the deformed law, transfer with the same error, and the true-law variation bound applies to these bounded marks. No term is discarded before assessing its native expectation.

The true restricted Gram entries differ from the flat Pf-weighted holonomy Gram of 01:42 by \(O(\beta^{-1/2})\) **independently of K**. Its genuine fixed-mode positive subspaces therefore survive up to full spatial packing count. One can also retain the growing \(\Theta((\log\beta)^6)\) momentum-pair space and all 16 spin combinations per pair using a sufficiently small \(a\log\beta\) raw integer momentum window as in 01:42, absorbing the polylog dimension loss against the positive lower floor \(\beta^{-Ca}\). This is original noncommuting independent-link RP on a fixed regular small-cap *restricted geometry*, not a statement about other half-supported fields, the canonical-cap complement, arbitrary dense bulk histories, or the ambient B02 gate. No score claim.


## Quantitative upgrade: the entire canonical fundamental chord cap

For canonical \(M=1\), choose \(\omega=3\) radians for the fixed spatial toron and take sufficiently large even N (including the large multiples of six). Then the preceding regular lower bound actually covers the **entire** original cap \(\|I-V_i\|_{\mathrm{fund}}<1/120\), equivalent to \(1-\Re V_i<1/28800\), with the original smooth plaquette factor on its support. Here are explicit sufficient constants; this does not extend the chart to independent bulk/spatial links.

Let \(h=1/60\). The adjoint link perturbation is at most \(h\) because \(2|\sin a|\le 2\|I-\exp(a n)\|_{\mathrm{fund}}\). In the Hermitian Wilson stencil there is **no factor of two** for the two temporal hops: the forward and backward spin projectors \((I\pm\gamma_4)/2\) have orthogonal domains and ranges and commute with time shifts and color, before multiplying the unitary \(\gamma_5\). Thus \(\|\Delta H_W\|\le h\) and its gap at the original cap is at least \(g=1-h=59/60\) from the flat free gap 1. The same reasoning for weight conjugation gives \(\|W_t^{-1}H_W W_t-H_W\|\le d=e^a-1\) with \(a=1/4\); only temporal hops change and their chiral pieces are orthogonal. The reciprocal weight conjugation has the same bound. Since \(W_t=1\) on the two seam endpoint slices, the endpoint sign difference factorization, including the overlap half normalization, yields
\[
 \|K_\theta\|\le\frac{h}{2\pi}
       \int_{\mathbb R}
       \frac{du}{(\sqrt{g^2+u^2}-d)^2}
       \le \frac{hg}{2(g-d)^2}<.017 .
\]
The first inequality is the literal imaginary-axis two-resolvent difference restricted to the changed stencil; the last uses \(e^{1/4}<1.285\).

We can also bound the free \(\|G_\theta\|\) explicitly. At fixed shifted spatial momentum q put \(A=\sum_{i=1}^3(1-\cos q_i)\), \(s=|\sin q|\). The \(M=1\) Wilson mass has \(W=A-\cos p\) and \(\rho(p)=\sqrt{A^2+1+s^2-2A\cos p}\). The literal inverse noncontact symbol is
\[
 (D_0^{-1}-I)(q,p)=
 -i\left(\gamma_{\rm spatial}\cdot\sin q+\gamma_4\sin p\right)
 \frac{\rho(p)-W(p)}{s^2+\sin^2 p}.
\]
The elementary fraction without \(\rho-W\) has temporal position coefficients of operator norm at most \(e^{-E|t|}/\cosh E\) with \(E=\operatorname{arsinh}s\): the scalar denominator Fourier coefficients at even \(2n\) are \(e^{-2E|n|}/(s\sqrt{1+s^2})\), odd ones zero; the spatial numerator therefore only contributes on even displacements, and multiplication by \(\sin p\) contributes a first difference only on odd ones. These two pieces do not need to be added at any given position. The signed AP image sum in each charged color, even with arbitrary holonomy angle, has absolute bound multiplier at most \((1+e^{-NE})/(1-e^{-NE})<1.12\), since \(NE\ge N\operatorname{arsinh}|\sin(3/N)|\to3\) for even N. In the neutral AP color the exact alternating image multiplier is at most one for the even and the odd piece separately: it is the absolute difference or positive sum of the two geometric exponentials divided by \(1+e^{-NE}\). The \(s=0\) case is its ordinary finite AP limit. The same pointwise norms hold in the relocated cut gauge.

The Wiener norm in time of \(f(p)=\rho(p)-W(p)=\rho(p)-A+\cos p\) is at most 4 uniformly in q. To prove it, let \(c_j\) be the Fourier coefficients of \(\rho\). The binomial series of \(\sqrt{1-u\cos p}\), \(u=2A/(A^2+1+s^2)\in[0,1)\), shows \(c_j\le0\) for \(j\ne0\) since every Fourier coefficient of every power of \(\cos p\) is nonnegative and every nonconstant binomial term has a negative coefficient. Also \(c_0\ge A\) by the average Euclidean norm bound. Only the first harmonic changes sign potentially in f, so
\[
 \|f\|_{\rm Wiener}
 =2c_0-A-\rho(0)+2|c_1+1/2|+2c_1
 \le 2\sqrt{A^2+4}-A-\max(1,|A-1|)+1 \le4 .
\]
Use \(s^2\le3\), the free gap \(\rho(0)\ge1\), and \(\rho(0)\ge|A-1|\). The last scalar bound follows by convexity for \(0\le A\le2\) and monotonicity for \(A\ge2\). Time convolution of the elementary fraction with f, including the same twisted time boundary phases, thus gives a scalar matrix-entry-in-time norm at most \(4\cdot1.12\) for the complete noncontact inverse. Restoring the identity contact and using the weighted time Schur bound in each spatial Fourier block,
\[
 \|G_\theta\|\le1+4(1.12)\sum_t W_t(t)^2
 \le 1+\frac{2\cdot4(1.12)}{1-e^{-1/2}}<24 .
\]
In the last step \(e^{-1/2}<.607\). Consequently \(\|K_\theta G_\theta\|<.408<1/2\) uniformly on the whole canonical independent-link cap. This validates every relative inverse and trace-log segment of the preceding proof there, with no small regular subcap left. It also explains why the original AP neutral sector and the spatially shifted charged sectors must be estimated separately. The conclusion is now true for independently variable, non-neighboring actual seam links, up to packing count, on their entire original canonical cap in this pinned Cartan geometry. It still does not address arbitrary ambient independent-link histories or establish full B02.


## Adjacent independent seam links with true Wilson coupling

Pairwise non-neighboring variable sites can now be relaxed. Allow any pattern of K variable spatial sites on the seam such that each variable site has at least one *pinned* spatial nearest neighbor. This permits adjacent varying sites, with actual coupled seam-plaquette weights, and fixed positive spatial density. Retain the actual admissible domain of all variable configurations whose plaquette chords meet the canonical fundamental cap. A plaquette to a pinned neighbor has chord exactly \(\|I-V_i\|_{\rm fund}\), so the entire operator estimates above remain valid. The changed **temporal** link endpoint pairs remain disjoint as linear stencil supports even for spatially adjacent varied sites.

There is no longer a product Wilson action, but its literal seam energy satisfies
\[
 c \sum_i|\xi_i|^2\le S_W\le C\sum_i|\xi_i|^2
\]
on the full cap. The lower bound follows by choosing one pinned-neighbor plaquette per variable site (distinct from those of other variable sites), conjugations preserving the chord. The upper bound follows from the unitary product triangle inequality for a plaquette between two variables, and degree bounded by six. It is enough for the thermal plane-wave proof to control the **sum** \(\mathbb E_{\nu_0}\sum|\xi_i|^2\), not every individual conditional moment. This bound is \(CK/\beta\) on the true coupled \(\theta=0\) Pf law. To verify it, compare the exact normalization at \(\beta\) and \(\beta/2\) with Haar coordinate integrals. The independent coordinate box of radius \(c/\sqrt{\beta}\) at each variable lies strictly inside every original plaquette cap for large \(\beta\), and on it \(\beta S\le CK\); the actual remaining Pf ratio there has lower bound \(e^{-CK}\) by the uniform anchored trace bound. This gives a lower normalization \(e^{-CK}\beta^{-3K/2}\) in units of the flat Pf. Conversely the complete domain at \(\beta/2\) is controlled by \(e^{CK}\beta^{-3K/2}\) from the Gaussian upper integral and the original Pf bound \(e^{C Q+C N^{-3}\sum|\xi|}\), absorbing the latter by the quadratic and a constant per site. The smooth per-plaquette collar is positive near identity and bounded above; its lower and upper contributions to these comparisons cost at most \(e^{\pm CK}\) because only \(O(K)\) plaquettes change. Thus \(\log[Z(\beta/2)/Z(\beta)]\le CK\); Jensen applied to \(\mathbb E_\beta e^{\beta S/2}\) gives \(\mathbb E_\beta S\le CK/\beta\).

All remaining proof steps only use the averaged plane-wave link bound, the time localization of the perturbed seam, and the fact that the original bare Wilson/collar measure is independent of \(\theta\), not factorization in individual V variables. The same \(O(\beta^{-1/2})\) true physical Gram comparison and growing positive subspaces therefore hold on this adjacent-link canonical geometry at packing-order counts. This is a genuinely coupled spatially varying seam law with true independent Haar coordinates before weighting, not the common-seam geometry and not an ambient all-links RP assertion.


### Quantitative review

The canonical bound's constants using the stated inputs are \(\|K\|\le0.016756474\), \(\|G\|\le23.771787\), and product less than \(0.399\). The analytic estimates use \(W=1\) on both actual endpoint slices, the orthogonal temporal Wilson spin projectors, and even-\(N\) charged shifts away from every sine zero. For neutral AP, the odd time component has the positive sum of the two exponentials, but the denominator \(1+e^{-NE}\) is equally necessary. These facts preserve the correct AP normalization. Adjacent variables have disjoint temporal hopping endpoints, not independent gauge actions. The bound on their summed thermal quadratic size is sufficient precisely because the input is a normalized spatial plane wave, so no coordinatewise moment or product measure is asserted.
