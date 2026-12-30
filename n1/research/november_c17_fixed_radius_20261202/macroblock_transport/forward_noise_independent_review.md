# Independent review of actual forward-noise source transport

Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/acceptance_audit`. Human operator: Li Botao. This is a distinct internal AI mathematical and scope review, not external human refereeing or a Lean certification. The reviewer did not author the main derivation. This review is separate from the frozen deterministic source review.

## Verdict and reviewed bytes

**Accept the stated actual forward-noise estimate, under its explicit fine-field curvature cap and the supplied `Branches` hypotheses.** It integrates the real tagged October transition kernels and pays the intermediate-history mismatch with a normalized SU(2) noise tail. It concerns a complete conditional kernel generating polynomial with the fine Grassmann field still retained. Its endpoint statement is integrated in terminal probability Haar. It does not establish a posterior estimate at a specified terminal field or a normalized physical continuum estimate.

Reviewed SHA-256 values:

| File | SHA-256 |
|---|---|
| `forward_noise_source_transport.md` | `28495f40c296a0f190d3b85ae83051fa3c793b279fcd040b4d114f1b63d77519` |
| `verify_forward_noise_source_transport.py` | `702a13e5b4376572d46bfe4e6722da1a30067e7399f0c064dcc1e98f5a4aaa52` |
| `forward_noise_sources.json` | `75b71827b6c9b1371ba50c2407c56eee8db1afc6a9b417fcdc42f60686613b37` |

The earlier deterministic proof at recipient commit `f58bb8492022d9c07403c394197209f084f2117a` retains SHA-256 `ba15cbcbeac5b198129df5280bd4c2f23f901c390f6ae9eeb9f5d72d36d8f958` and Git blob `a42955e6b16c0d0dc97080ec853e35206350986d`. It was not rewritten for this extension.

## Independent mathematical checks

1. **The actual probability law.** I independently read the pinned October `StepData.likelihood`, `noise`, `chosen`, `noise_mass`, `density_total`, and `isKernel` definitions and proofs, as well as the recipient's literal SU(2) kernel formula. The physical tag likelihood depends on the incoming field and sums to one under the supplied `Branches` hypotheses. Conditional on the past and current tags, right Haar translation converts every outgoing link into an independent noise with density `Z(a_j)^-1 exp[-a_j price(g)]`, where the actual stiffness is exactly `a_j=beta_j*kernel_j.penalty`. The forward union bound needs no independence between later tags and previous noises. It does not condition on later tags. The manuscript preserves the `Branches` requirement for the existing measurable normalized kernel; its separate pointwise frame argument does not claim to prove those hypotheses.

2. **Haar normalization and tail constant.** The SU(2) probability-Haar angle density is `(2/pi) sin(theta)^2`. On the cap `theta <= (1+a)^(-1/2)`, the exponential is at least `exp(-1/2)` and `sin(theta)^2 >= theta^2/4`. Integration gives exactly `Z(a) >= exp(-1/2)/(6*pi*(1+a)^(3/2))`. Since the defining chord squared is twice the price, the numerator on the event `chord>r` is at most `exp(-a*r^2/2)` times a Haar probability at most one. This yields the displayed `6*pi*sqrt(e)` tail factor without a missing link-normalization factor. The estimate is for fundamental SU(2) curvature. Adjoint smallness alone would not imply the stated fundamental cap near a central plaquette.

3. **Every minimizing and fallback frame.** For the anchored axial comparison, the closed route has at most `16R` edges and stable axis sorting costs at most `128R^2` orthogonal swaps. Each coordinate retains its original step order, so the sorting remains in its coordinate box; cancellation then gives the identity on the cover. Each inverse or conjugated plaquette has the same chord bound. The actual score averages all ordered pairs and 24 coordinate orders. Isolating the center-to-point term costs at most `24*n^2` in the price, and therefore at most `sqrt(24)*n` in chord. The chosen `M=5*n*A` pays this factor. The actual fallback frame is the center-normalized axial frame, whose comparison loop has the same length bound. Thus the estimate covers every tag of nonzero likelihood. I requested the wording “at most n^2 pairs” when `R` bounds varying patch radii; that correction is included.

4. **Prediction and curvature constants.** Replacing the two connector frames costs `2M*kappa`; its remaining comparison loop has length at most `8R+6 <= 16R`, giving total `D*kappa`. A global minimizer of the actual weighted bond cost is within `2D*kappa` of the straight predecessor product by weighted triangle inequality and Cauchy–Schwarz. This uses only nonnegative weights summing to one and the minimizing property, without a smooth chart assumption. For an actual noise of chord at most `r`, tiling the coarse square by nine fine plaquettes then gives `kappa_j <= (9+8D)*kappa_(j-1)+4r`. The fundamental-to-adjoint comparison costs its factor two. With `F=9+8D`, the bounds `kappa_j <= 2F^j r` and `eta_j <= F^j r` follow exactly. Substitution into the frozen packet's tube gives equation (14) with the entire history sum retained.

5. **The dependency footprint includes the frame reads.** The source's frames are functions on lifted patch points, so the comparison is performed on the cover, retaining periodic link reads and any repeated images. The declared noise origins obey `||x||_infinity <= H_j+1`; there are at most `4(2H_j+3)^4` distinct positive oriented noise links. The plaquette bound applies to plaquettes with vertices inside the same box. For any such outgoing link the two actual patch frames, the connector, and a plaquette collar lie within predecessor radius `3H_j+R+7`. The exact difference `H_(j-1)-3H_j=2(R+4)` pays this read, with margin. The initial radius `H_0+2` is sufficient. I requested these origin and vertex conventions explicitly; the correction is included. Periodic repetitions decrease the count, and inverse orientations introduce no additional independent noises.

6. **The complete source error and endpoint integral.** The frozen identity remains exact before the fine Berezin integral, including its complete contact and scalar normalization. On an arbitrary compact history, both means have norm at most `L^(-1/2)`, and `0 <= c_* I-c_H <= (L-3)I/(6L)`. These give the global complete-source bound in equation (19). On the good event the previously reviewed tube estimate applies. Splitting the genuine forward expectation into good and bad events and applying the union bound gives equation (20). The last gauge kernel has total mass one at every previous history, so the triangle inequality gives the stated terminal-Haar integral of the kernel-coefficient difference. The direct comparison polynomial depends only on the fixed initial field and fine Grassmann variables, allowing its displayed norm factor to be pulled out.

7. **Subsequent integration costs are not lost.** I requested that the manuscript explicitly identify the original fine Grassmann field as retained in this normed object. The revised text does so. Multiplying an incoming fine interaction or source polynomial pays its complete norm. Taking the full fine Berezin integral subsequently also pays the coefficient-extraction norm `r_lambda^(-12V_fine)` in the stated uniform-radius convention, with the original charge orientation. An intermediate-history-dependent amplitude needs its actual weighted expectation and weighted tail. Neither operation inherits a fresh current-volume bound from the unweighted forward estimate. At a fixed terminal gauge field, posterior normalization introduces a density denominator and a tilt; the proof correctly does not claim that conclusion.

## Size and acceptance boundary

The constant dependence is explicit and substantial. For the admissible example `J=4`, ratio three gives `R=21` and `F=15438758759433`. At `b=2`, equation (10) requires

\[
r=\frac{\varepsilon}{555795315339750}.
\]

The theorem does not certify the current numerical parameters against this domain. For fixed depth, patch radius, and admitted fine cap, the actual noise-complement term tends to zero as all actual stiffnesses tend to infinity. No rate uniform in depth on a prescribed tuned trajectory is proved. The union count is local to a finite dependency footprint and does not introduce total lattice volume, but its displayed depth dependence remains.

Compared with the frozen deterministic theorem, the new result removes the need to assume the intermediate mismatch tube independently: an explicit event of the actual forward noise now supplies it, and its complement has a proved probability price. The initial fine fundamental-curvature cap, its complement under the physical signed law, the signed partition normalization, fixed-terminal posterior control, and a common tuned trajectory remain unpaid. This is a new bounded actual-kernel supplier, not C14/C15/C17 completion or a score increase. No ledger change is supported by this review.

## Source audit and replay actually run

I independently fetched all five immutable sources in `forward_noise_sources.json`. Their returned Git blob hashes agree with the manifest. I separately recomputed both Git blob SHA-1 and SHA-256 from all five cached files; every comparison passed. I read the cited actual-kernel, patch, chord, recipient-kernel definitions and the previously reviewed frozen source theorem. No donor Lean build was run.

I ran:

```sh
python3 -I -B n1/research/november_c17_fixed_radius_20261202/macroblock_transport/verify_forward_noise_source_transport.py --json
```

Result: exit `0`, **844 exact assertions**, with **157,464 radius-one patch-loop cases** and **25 exact coefficients of the actual one-link Haar partition function**. The loops are counted separately from assertions; they are not 157,464 Haar samples. The other checks use integer/Fraction arithmetic for the frame constants, exact history recurrences, full dependency-box inequalities, source contact cost, and finite mixture arithmetic.

The script's frozen-source string check is only a contract-presence control. The separate exact source hash comparison and the existing independent source-polynomial review provide the immutable-source audit. These finite checks support the displayed calculations; the normalized tail and arbitrary finite-chain assertions rest on the analytic proof. No physical multi-link Haar integral, original signed fine integral, or Lean proof was executed.
