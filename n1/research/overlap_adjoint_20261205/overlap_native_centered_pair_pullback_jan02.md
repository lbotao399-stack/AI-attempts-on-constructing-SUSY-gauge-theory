# Centered magnetic pair: direct zero-mode pullback and the missing wave-normalized compression

Issue [305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), adjoint-overlap U04/U16/U17. Input `0aaaa2bcfc610ded9eafad8036c438bb4ea571a0`. Li Botao, operator; OpenAI Dot, 2 January 2027. This seeks a relative local P chart lower bound without proving the entire marked source producer. It gives an exact reduction to a wave-normalized compression on the actual microscopic four-plus kernel, and isolates why the naive smoothing bound cannot discharge it. No unconditional lower bound or grade claim.

## Centered source pullback on the original history

Use [Words (1)–(2)](overlap_occupied_words_dec24.md), [Chain (4)](overlap_occupied_chain_dec24.md), [Readings (1)](overlap_occupied_readings_dec24.md) and the original fixed-ratio P period and A fit in [Pair (1)–(3)](../mass_gap_20261227/gap_twisted_pair_dec27.md). The same-plus source in Pair is centered, not the ordinary source with the contact Gaussian. At each fixed regulator and auxiliary history the column from the bare lattice to the terminal lattice is

\[
 B=(e^{z_0/2}S_0)\cdots(e^{z_{N-1}/2}S_{N-1}).
\]

Each factor is the actual real color, spin-blind column including its lifted spin sign and seam transport. Thus \(B\) intertwines chirality and quaternionic structure. In (1) of Readings the centered polynomial is the bare centered polynomial evaluated at \(B^T\eta\). Equivalently Chain (4) transports the centered letter \(X_c\) to \(BX\), including its full ordering. It follows **exactly** on each auxiliary history that a terminal centered plus insertion with a nonnegative real scalar profile \(p\), namely

\[
 T_p=\tfrac12 X_c^T C P_+ p X_c,
\]

is the bare centered plus form with profile matrix \(B^*pB\). Indeed \(B^T C P_+pB=C P_+ B^TpB\), and \(B\) is real on these actual slots. The same identity holds for the **single joint centered exterior-source coefficient** with two labelled insertions, using one set of independent source occurrences, and every retained terminal gauge test, before or after the gauge integrations. It is not the ordinary product of two separately contact-subtracted microscopic quadratic operators. The centered X letters anticommute, so the homogeneous substitution applies to the whole ordered four-letter coefficient without additional contractions. The disjoint support margins below also ensure that the two original separated profiles and the pulled-back terminal profiles do not overlap; the argument does not transfer an overlap identity to ordinary sources. No ordinary contact factor is dropped because these are the centered letters of Pair. In particular the terminal insertion depends on the common history through \(B\) in its bare expression; it is not the original raw local profile renormalized by fiat.

On every microscopic configuration with precisely four complex plus null columns and no minus null column, take a paired frame \(E\) of that kernel. For any two positive semidefinite quaternionic profile matrices \(J,K\), the centered same-plus coefficient equals the same nonnegative reduced Pfaffian times

\[
 \mathcal P(E^*JE,E^*KE),\qquad
 \mathcal P(H,G)=(\tau H)(\tau G)-\tau(HG),\quad \tau=\tfrac12\operatorname{Tr}_{\mathbb C}.
\tag{1}
\]

This is the same paired exterior coefficient as Pair (3); diagonality of the profiles is not used in the Pfaffian polarization. It follows by compressing the two antisymmetric forms to the four occupied missing plus slots and evaluating their polarized Pfaffian there. On every other kernel rank or chirality the coefficient remains zero: a centered pure-plus excitation changes only the plus holes, and the mixed nonzero two-colour slots always require the matching minus removals, as in the paired block expansion of Words §2. Ordered same-plus signs in the two mass insertions cancel as in Pair. The quaternionic rank-two map \(H\mapsto(\tau H)I-H\) preserves positivity (its two eigenvalues are interchanged), so \(\mathcal P\) is separately monotone on positive semidefinite inputs. Both bare local and pulled-back terminal pairs are nonnegative on the actual history. These are statements about the positive original bare saturation coefficient, not about individual signed intermediate arrays.

## Exact Schur comparison and the missing strength

In Stationary §1 the gauge smearing column has scalar row weights \(L^{3/2}w(x-Ly)\) multiplying colour path averages of operator norm at most one, with \(w\) a convolution of centered uniform L-block probabilities. Thus \(\sum_xw(x-Ly)=1\). Also \(\sum_yw(x-Ly)=L^{-4}\): the centered single L-block partitions the integer lattice modulo the coarse sublattice, and convolution with any probability preserves this constant. On the finite lifted torus the same summation counts all path copies; the spin and color twists have operator norm one. The elementary block Schur estimate therefore gives

\[
 \|S_s\|^2\le L^{-1},\qquad
 \|B\|^2\le L^{-N}\exp(\sum_{s<N}z_s).
\tag{2}
\]

It applies even to a hard repaired path because the path matrices are unitary and no cancellation is needed. On the fixed P period take terminal test profiles \(p,q\) supported with a margin inside the regions on which the original bare profiles \(f,g\) have positive minima. The physical radius of a row of \(B\) is bounded by \(C\sum_{s<N} a_s\), since the averaging length at each fixed-ratio step is fixed in its coarse units. The closure of a smaller terminal subregion can be chosen so this row support stays in the corresponding region of the bare profile, provided their physical radii are sufficiently large compared to the terminal spacing; this is the geometry of Pair's fixed large P chart. For a selected terminal profile with empty row support the estimate is trivially true; only nonempty profiles with a margin are used. In particular terminal seam twists leave the actual row support unchanged. Consequently

\[
 B^*pB\le c_{f,p}L^{-N}e^{\sum z_s} f,\qquad
 B^*qB\le c_{g,q}L^{-N}e^{\sum z_s} g.                     \tag{3}
\]

This uses only positivity, the support inclusion, and (2), not a new bare bilinear coefficient. Multiplicative constants from the fixed positive A normalization may be kept explicit. In Pair (2), the prescribed raw source weight per microscopic site is

\[
 w_N=a_N^4h^{-2} L^{3N}/\prod_{s<N}\lambda_s
     =a_0^4h^{-2} L^{-N}/\prod_{s<N}\lambda_s .
\tag{4}
\]

Comparing the terminal pair with source weight \(a_0^4h^{-2}\) per terminal site to the actual bare pair with source weight (4), (1)–(3) prove the exact positive inequality of the undivided measures, including a nonnegative terminal gauge chart test:

\[
 \mathcal Z_P^{\rm bare}(f,g;F)\ \ge\
 \frac{\mathcal Z_P^{\rm terminal}(p,q;F)}{c_{f,p}c_{g,q}(e^{\sum z_s}\prod_s\lambda_s)^2}.
\tag{5}
\]

Any common scalar compensation cancels once; terminal pair coefficients are those of the original unmarked ket with explicit terminal insertions, with no marked source generation. On the actual magnetic weak chart the latter coefficient can be estimated by the four missing columns in [Band (9)–(10)](../mass_gap_20261227/gap_twisted_band_dec27.md) and the fixed terminal unmarked correction bound: the four-slot principal coefficient is the polarization of the compressions of \(p,q\), while the discarded higher excitation terms are controlled by the same total unmarked bound. This reduces the marked-source problem to the smaller request of bounding the compression of \(B^*pB\) on the original microscopic four-plus kernel in the units (4). It does not remove the need for the actual common unmarked terminal cap. Most importantly (5) is not a uniform lower bound unless its multiplier is controlled. By [Witness (2)–(3)](overlap_running_witness_dec25.md), \(\prod\lambda_s\) is comparable to \(\beta_N/\beta_0\), so (2) alone misses a divergent strength. A bound merely at fixed order on each wave or at each finite depth does not suffice.

## Native smooth histories show where the missing factor must come from

Consider exactly the smooth magnetic connection and sampled seam-compatible links of Band §1 on each level of the fixed P torus. For sufficiently large fixed terminal site side \(n_0\), the relevant weak tests hold on these sampled links: the site curvature chord is \(O(n_s^{-2})\) at level \(s\), whereas the weak thresholds decrease only logarithmically with the scale; the repair is inactive in local radial charts. In particular the column there uses actual smooth transports, not arbitrary matrices satisfying only a row norm. At every step, not just the last, the predictor selection and pre-noise tag law are normalized (November §7.1), and the ensuing exact bond noise is strictly positive on all representative link values at real finite coupling. At each finite depth take small link neighborhoods of the sampled fields at *each* resolution with the same seam charts. The strict local plaquette/repair margins persist there: the radius of a required cell is at most a fixed multiple of b_s and curvature chords are O(n_s^{-2}); their ratio to the weak threshold decreases along the geometric n_s and logarithmic x_s schedule after choosing the starting side and delay as in Pair (7). Repair (3) then makes the compatible column equal to the actual links on these reads, independent of the supported tags (site frame changes are gauge-covariant). The microscopic charged pair is strictly positive on a sufficiently small neighborhood of the smooth four-plus index stratum, by the positive reduced Pfaffian and positive profile compressions. Iterating the positive noise probabilities of each neighborhood under all normalized tag choices gives positive measure of the smooth-neighborhood histories at each finite N. This is support, not a uniform relative probability bound. The exact sampled deterministic histories used in (6)–(8) are therefore legitimate points of support, not a postulated typical random history.

Let \(J_{n_s}v(o)=n_s^{-2}v(o/n_s)\) sample a smooth continuum plus zero section in bundle frames on the unit torus. The normalized quadratic Gaussian is not used for this deterministic calculation. For the same genuine averaging kernel, \(\sqrt L\,S_s J_{n_{s+1}}v\) is the average of true transported samples with prefactor \(n_s^{-2}\), since \(n_{s+1}=Ln_s\). A coordinate path of the finite averaging stencil at level \(s\) has length at most \(C_L/n_s\) in unit-torus coordinates. Along each such path the difference from the value at its root is bounded by this length times a uniform sup norm of the covariant derivative of \(v\). This follows from differentiating the parallel-transported section along the path, including the actual seam identification. Thus the per-root pointwise error is at most \(C_v n_s^{-3}\), and

\[
 \|\sqrt L S_s J_{n_{s+1}}v-J_{n_s}v\|_{\ell^2}\le C_v/n_s .        \tag{6}
\]

The same estimate holds simultaneously on the four-dimensional continuum kernel by finite dimension. Wave-free rescaled blocks have norm at most one by (2), so telescoping on these fixed smooth sections gives, with \(\widetilde B=L^{N/2}e^{-\sum z_s/2}B\),

\[
 \|\widetilde B J_{n_N}v-J_{n_0}v\|_{\ell^2}
 \le C_v\sum_{s<N}n_s^{-1}\le \frac{C'_v}{n_0}.                  \tag{7}
\]

At the sampled microscopic links the usual half overlap has exactly four plus zero modes for large \(n_N\), with frames converging in \(\ell^2\) to the sampled continuum frame, by Band §§2–4 at width one (no stationary displacement at the bare level) and the physical singular-value compactness on this smooth connection. In (7), replacing the bare sample by that actual frame costs \(o_N(1)\), since \(\|\widetilde B\|\le1\). For a fixed terminal profile \(p\) positive on an open set, its continuum compression is positive definite by the same weak unique continuation argument as Pair §4. For fixed large \(n_0\), the sampled terminal compression approximates the continuum one by the ordinary Riemann sum. The uniform error \(C'_v/n_0\) in (7) is then below half its smallest eigenvalue after increasing the terminal side. Thus on this smooth history subfamily, for all sufficiently large \(N\),

\[
 E^*B^*pBE\ \ge c_p L^{-N}e^{\sum z_s} I_4 .                  \tag{8}
\]

The constants refer to one fixed smooth P bundle and one fixed profile. Equation (8) is a *lower* estimate along actual admissible smooth histories. Consequently an improvement of the crude Schur bound in the units (4), uniformly and pointwise on every admitted bare history, requires \(\sup_N e^{\sum z_s}\prod_s\lambda_s<\infty\) on these fixed A fits (use \(E^*fE\le\|f\|_\infty I\)). The bounds in Schedule Step and the smallness of each wave value do not imply this. [Loop (3)](overlap_window_loop_dec25.md) has distinct kinetic and mass readings; the wave derivative on the normalized mass reading is \(-v\), but the remaining vertex terms also enter the mass coefficient. Witness fixes the *mass minus kinetic* asymptotic, not this standalone wave sum. Thus assuming that wave and mass running automatically cancel would be an extra unproved statement. If that cancellation does not hold, (8) rules out the pointwise shortcut; it does not rule out a same-law averaged compression, because the smooth subfamily may carry arbitrarily small relative weight.

The required weaker estimate can be sought after integration: under the original positive bare pair measure restricted to the chosen common terminal chart, bound the two compressed form ratios of \(B^*pB\) to \(f\) and \(B^*qB\) to \(g\) in product average by \(C L^{-2N}(\prod\lambda_s)^{-2}\). This is a weighted estimate on the actual microscopic zero modes, not a bound on the abstract projection rank or free kernel. It needs the physical regular and exceptional history to control the shrinking of the zero-mode averages or the true wave response. Without such a bound or the full marked source generator, one cannot deduce the positive normalized local ratio uniformly. No score change.

## The specific wave/vertex quantity that remains to compute

This can be reduced to one concrete perturbative reading, rather than an unspecified wave sum. In [Loop (3)](overlap_window_loop_dec25.md) write the mass output before the wave and the mass subtraction as

\[
 K^o_j=[\mathcal T V+\mathcal T(WF)-(\mathcal T W)(\mathcal T F)]_{>0}+\beta_{j+1}^{-1}Q_j^o.
\]

Let \(a_j\) be its signed constant mass reading in units of the input normalized direction, precisely the scalar P3 reading in Loop (3) divided by the prescribed h². Since the wave derivative there has reading −1 in these units and the mass subtraction has reading 1, the exact perturbative relation is \(a_j=\alpha_j+\zeta_j\). The fixed-ratio Match (4)–(6) bounds \(h^2|z_j-\zeta_j|\le C_A L^{-1}\|R_{j+1}\|+p_jg^3\) with \(\|R_j\|\le x_j^{-11/8}\), so the fitted-wave discrepancy is absolutely summable after the prescribed delay. Witness (4) bounds the individual \(\log\widetilde\lambda_j-\alpha_j\) error by \(Cx_{j+1}^{-5/4}\); its endpoint comparison (13) gives a uniform bound on the accumulated difference between the actual \(\lambda_j\) and \(\widetilde\lambda_j\) products at the fixed starting level. Thus in that original scope

\[
 \left|\sum_{j<N}(z_j+\log\lambda_j-a_j)\right|\le C_{x,L,h},
\]

uniformly in the cutoff and retained A period. The variable-order Tangent (5)–(7) gives the analogous summability (positive minimum spacing of x_j) after matching the actual physical units. The desired uniform pointwise compression factor is therefore equivalent to a uniform upper bound on the partial sums of the *unsubtracted* constant mass reading a_j. The known mass-minus-kinetic coefficient in Witness does not compute this separate quantity: Pole (4) explicitly subtracts the kinetic contribution and annihilates a wave variation. Neither this packet nor the prior relative-wave product estimate for two different histories evaluates the absolute partial sums of a_j. The actual smooth-subfamily comparison locates the missing input precisely; to use a weaker averaged bound, the interacting physical path weights, including exceptional paths, must instead supply the missing compression relative to the bare pair measure.

Replay command: `python3 -I -B check_native_centered_pair_pullback_jan02.py`. Output: `PASS: 120 exact rational polarized Pfaffian/PSD comparisons; 12 exact averaging residue partitions.` The rational matrix checks use the real symmetric subclass tensored with a quaternionic line; the full quaternionic positivity proof is (1), not a finite test. Input pins: Words `72170af7001bbbb355ebe1409d7f09eb4df5b1f1`, Readings `a92a78a081cec9d934485e182e62f6b4763a7286`, Chain `c9c0d637e7553f0a75746d932f12cff6a0d4211e`, Witness `fc25eb5e0e1942bc56f8295f3e91f6762e24fed1`, Match `e3d30da0d8f82675dcd1fe6be16ec830ece9209b`, Loop `adfd5193f2963937adb8c996f1ea587c3362ee59`. Internal OpenAI Dot parent review accepted the deterministic exact centered-source and smooth-history scope with the contact and support clarifications above. No cross-family score acceptance.
