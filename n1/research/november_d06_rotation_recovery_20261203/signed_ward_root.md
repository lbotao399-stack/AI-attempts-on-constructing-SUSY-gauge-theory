# A sharp rotation estimate at an original signed, separated Ward zero

Use the original Wilson–Majorana regulator with temporal AP and spatial P, the full-clover separated Ward mass prescription, and the actual signed normalization. There is a joint sequence at its negative bare Ward zero on which the physically normalized local cubic gluino pair has angular defect \(O_F(a^2)\) for **every** compact test away from the diagonal and every physical rotation, with a nonzero coefficient of \(a^2\) for a fixed test and a fixed non-hypercubic rotation. The limit is the propagating **free massless** four-space cubic. For the first, fixed-period-fraction clock below, the root and signed normalization estimate are earlier repository results. For a second sequence the Ward separation stays at **one fixed physical unit** during the exhaustion; its simple root and mass-window extension are proved in this packet. Both sequences have the same sharp angular conclusion for the cubic and the fixed-roster bounds below. The last section specifies the fixed-clock mass and the two volume-independent source prescriptions.

## Imported signed supplier, with its domain

Let \(a=1/n,\ N=24n^8,\ \ell=Na,\ V=N^4,\ t_N=N/3\). Set \(g_N=\exp[-\exp(N^5)]\), \(\beta_N=4/g_N^2\), and choose the original simple separated Ward zero \(m_N=m_{\rm WI,N}(g_N)\). The pinned Ward theorem gives \(N^4m_N\to-b\) for a positive \(b\); in particular \(|m_N|\le B/N^4\) eventually. This calibration uses the time separation \(t_N/N=1/3\), which has growing physical length here. The scale-setting coupling in this construction is much smaller than logarithmic gauge running. [Original signed Ward zero](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/548321c0d44bf166c895ad11d69bf25978425a54/n1/research/october_ym_majorana_20261124/wilson/mass_root/simultaneous_signed_ward.md), [refined sign and coefficient](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/548321c0d44bf166c895ad11d69bf25978425a54/n1/research/october_ym_majorana_20261124/wilson/mass_root/separated_ward_refinement.md)

Let \(P_{m,2k}\) denote the **undivided** complementary Pfaffian tensor on unit fine rows in the nonwrapping tree frame, \(P_m=P_{m,0}\), \(\mu_\beta\) the pure Wilson probability and \(I\) the flat AP/P reference. Equation (1) of the pinned comparison gives
\[
 \max_k\int\left\|
 \frac{P_{m,2k}(U)}{\int P_m\,d\mu_\beta}
 -\frac{P_{m,2k}(I)}{P_m(I)}\right\|\,d\mu_\beta
 \le \eta_N=\exp(CN^4\log N-N^5).
 \tag{S1}
\]
It also gives \(\int P_m\,d\mu_\beta\ge P_m(I)/2>0\) for sufficiently large \(N\) in the stated mass window. This is an estimate of the original normalized signed tensors, including singular backgrounds. The pure probability in its *norm* integral does not replace the numerator's Pfaffian. Only the dimensionless estimate (1) is imported. Its proof uses \(N,g,m\), tree distances, a finite AP gap and finite Pfaffian polynomial bounds; it contains no physical length \(\ell\). The separate fixed-\(\ell\) continuum conclusion in the prior note is not used to extrapolate in volume. [Original signed all-row comparison](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/548321c0d44bf166c895ad11d69bf25978425a54/n1/research/october_ym_majorana_20261124/wilson/mass_root/simultaneous_free_hierarchy.md), [input manifest on the D06 base](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/496b64b7c802cf87e13431a8b22630ea45a352a2/n1/research/team_20261124/c14/canonical_source_metric_20261125/continuation/refining_original_ward/source_manifest.json)

Use the same ordered, local, gauge-invariant cubic sources and physical normalization \(a^{-9/2}\) per cubic as in [the weak-field note](weak_field_comparison.md). The six rows evaluating a fixed polarized pair have norm one. Each endpoint's tree-frame gauge matrix has determinant one in color and drops from its cubic. Applying (S1) at \(2k=6\) bounds the difference between the true physical cubic kernel and the free finite-thermal cubic at mass \(m_N\) by \(a^{-9}\eta_N\). Allowing all tensor components costs only fixed finite polarization constants. This step uses no sign assumption about individual interacting backgrounds.

## Removing the torus and the tiny negative mass

Write \(Q(p)=[w(p)+i\Gamma(\sin p)]^{-1}\), \(w(p)=\sum_\mu(1-\cos p_\mu)\), on the unit-lattice Brillouin torus at dimensionless mass zero. With \(p\) represented in \([-\pi,\pi)^4\),
\[
 w^2+\sum_\mu\sin^2 p_\mu
 \ge\sum_\mu[(1-\cos p_\mu)^2+\sin^2p_\mu]
 =4\sum_\mu\sin^2(p_\mu/2)\ge4|p|^2/\pi^2 .
\]
All singular values of \(Q^{-1}\) equal the square root on the left. The temporal AP shift gives \(|p|\ge\pi/N\) on the finite grid. Thus, at all sufficiently large \(N\), the inverses at masses 0 and \(m_N\) have norms at most \(N/2\) and \(N\), respectively. Their dimensionless difference in operator norm is at most \(B/(2N^2)\) by the resolvent identity. This uniform gap is used only at the **free** links after (S1).

Let \(j=x-y\in\mathbb Z^4\) be the displacement in the common lifted chart. The finite mass-zero inverse block is the normalized shifted \(N^4\)-point Fourier sum of \(e^{ip\cdot j}Q(p)\); the infinite inverse block is the corresponding normalized Brillouin integral. Their dimensionless difference obeys
\[
 \|G^{\rm AP/P}_{N,0}(j)-G^\infty_0(j)\|
       \le C(1+|j|)/N .
 \tag{S2}
\]
Here is a direct quadrature proof at the massless singularity. Put \(h=2\pi/N\) and tile the momentum torus with cubes of side \(h\) centered at the shifted grid. The finitely many centers within \(4h\) of zero have norm at least \(h/2\), so the contribution of their sampled terms is \(O(h^3)\); the integral over their cells is also \(O(h^3)\) since \(\|Q(p)\|\le\pi/(2|p|)\). Elsewhere \(\|\nabla Q(p)\|\le C|p|^{-2}\), by differentiating the inverse and using bounded trigonometric derivatives. Each cell has radius \(h\), so distance to the singularity there is comparable to its center distance \(\rho\). The sum-minus-integral error on the cell is at most \(Ch^5(\rho^{-2}+|j|\rho^{-1})\). An annulus \(2^kh\le\rho<2^{k+1}h\) contains at most \(C(2^k)^4\) centers by cube volume. Summing these dyadic bounds up to the finite diameter gives \(Ch(1+|j|)\). Integrality of \(j\) makes the integrand periodic across the nonsingular Brillouin faces, so the same chart argument covers face-crossing cells. This proves (S2) and accounts for the AP seam without an infinite-volume hypothesis for the interacting hierarchy.

On a fixed compact physical support \(|j|\le C_H n\). After restoring the \(a^{-3}\) factor on a contraction,
\[
 \left\|a^{-3}G^{\rm AP/P}_{N,m_N}(j)-a^{-3}G^\infty_0(j)\right\|
 \le C_{B,H}n^3(N^{-2}+(1+n)/N)=O_{B,H}(n^{-4}).
 \tag{S3}
\]
In the color-diagonal reference every internal Wick pair at one cubic has two different colors and vanishes. The surviving pair is the symmetric cube of the propagator (equivalently the scalar cube on polarized spinors). For separated supports the infinite free physical propagator is uniformly bounded, as is its finite partner by (S3). Cubing costs a fixed constant. Consequently the original signed physical cubic kernel and the **infinite mass-zero free lattice** cubic kernel have absolute difference
\[
 O_{B,H,r}\big(n^{-4}+n^9\eta_N\big)=o(a^2)
 \tag{S4}
\]
on any fixed bounded region separated by \(r>0\). Collision configurations have no role in this estimate.

## Spin rotation, sharpness and signed infinitesimal residual

The mass-uniform [free separated comparison](free_wilson_separated.md) extends to \(M=0\) at fixed \(a\) by dominated convergence on compact momenta, with \(1/|p|\) integrable, and by its differentiated high-momentum estimates. The first Wilson correction has multiplier \(-|p|^2(i\Gamma(p))^{-2}/2=I/2\) away from \(p=0\), so its position kernel is supported only at the origin. In the separated sector, on the actual signed Ward sequence, (S4) consequently gives pointwise absolute \(O_{H,r}(a^2)\) convergence of the cubic to \(S_0(X-Y)^{\otimes3}|_{\operatorname{Sym}^3}\), \(S_0(Z)=\Gamma(Z)/(2\pi^2|Z|^4)\). Polarizing in a \(+1\) eigenvector of \(\gamma_1\) and taking nonnegative disjoint bumps with displacements near \(+e_1\) gives a strictly positive continuum reading. The correct dual and ordinary spin actions act on every slot. No independently rotated gauge history is assumed.

For every smooth compact separated test tensor \(F\), the finite-angle defect of the actual signed normalized cubic is \(O_F(a^2)\), uniformly over arbitrary physical rotations. In fact the same estimate holds for \(\sup_u|T_n(LF_u)|\) and the centered-difference residual \(\sup_u|T_n(L_a^{(k)}F_u)|\) for each fixed \(k\ge1\). To see this, apply the pointwise \(O(a^2)\) estimate to \(G=LF_u\). Symmetric-cell quadrature contributes \(O(a^2\|G\|_{C^2})\); the continuum integral of the full orbital-plus-spin generator is zero. The physical kernel is uniformly bounded on the stencil's common separated halo, so replacing the derivative costs \(O(a^{2k}\|F\|_{C^{2k+1}})\). These are precisely the arguments of (W7)–(W8) with \(P_a=S_0^{\otimes3}|_{\operatorname{Sym}^3}\). Simultaneous translations in a bounded set obey the same comparison. The limiting distribution is the same for the original and all rotated tests.

Finally (S4) is \(o(a^2)\) for both orientations. Thus the signed path inherits the fixed-test sharp example from the [second-order angular coefficient](free_wilson_separated.md): for a \(45^\circ\) rotation in the \(12\) plane, a rank-one polarized positive product of bumps around displacement \(r e_1\) can be chosen with angular defect \(a^2 c_F+o(a^2)\), \(\operatorname{Re}c_F<0\). At that displacement the polarized coefficient density is \(-15/(4\pi^6r^{11})\), with the ordered test difference used in the companion calculation.

For any fixed number of these same local cubic insertions at pairwise separated points, (S1) applies to their unit rows with the product of the physical factors. Odd total Grassmann degree vanishes exactly. For even degree, color diagonality in the free reference eliminates every same-site contraction in its source Pfaffian; each remaining contraction joins separated sites. The finite product of uniformly bounded factors inherits the \(O(a^2)\) upper comparison, with constants depending on the roster, support and separation. This extends the upper bound to the separated cubic subalgebra. It gives no uniform assertion over unbounded source degree or at collisions.

The Ward calibration here is tied to a fixed fraction of the thermal period, rather than a fixed physical separation during exhaustion. The chosen gauge coupling produces a free hierarchy in this sector. The construction does not supply the corresponding estimate on an interacting trajectory with physical running, the mixed gauge/current source roster, or the full common D10 limit.

## Fixed-degree local gluino polynomials with explicit mixing

There is a single larger source scheme on the same signed Ward sequence. At each site take any homogeneous polynomial \(A(\chi_x)\) of degree \(d\) in the twelve local spin/color generators, with color indices contracted to an adjoint \(SU(2)\) singlet and any fixed output spin components. Use the finite-cutoff observable
\[
 {\cal O}_{A,n}(x)=a^{-3d/2}\ {:A(\chi_x):}_{C_{N,m_N}(0)},\qquad
 C_{N,m_N}(0)=G^{\rm AP/P}_{N,m_N}(0)\, C^{-1}.
 \tag{S5}
\]
Normal ordering is the finite alternating Wick subtraction of all internal pairs with this **free thermal** covariance, not with an unknown interacting correlator. More explicitly, for a monomial sum over disjoint sets of pairs of its slots, using \((-1)^h\) times the ordered fermionic pairing sign and the product of the \(h\) prescribed covariance entries, leaving the unpaired variables in order. The term with no pairs is the monomial itself. Lower-degree components and their power-divergent physical scaling are thus specified explicitly. Polynomials of several engineering degrees may be combined after specifying the factor for each homogeneous part.

At the free links, color is diagonal and the complete shifted AP/P momentum set is invariant under \(p\mapsto-p\). Every sine numerator therefore drops from the on-site Fourier sum, so the spin part of \(G^{\rm AP/P}_{N,m_N}(0)\) is \(\kappa_N I_4\) with scalar
\[
 \kappa_N=\frac1{N^4}\sum_{p}
 \frac{m_N+w(p)}{(m_N+w(p))^2+\sum_\mu\sin^2p_\mu}.
\]
Thus (S5) uses the tensor \(\kappa_N C^{-1}\otimes I_3\). It is invariant under every local color rotation and the proper spin lift \(S C^{-1} S^T=C^{-1}\), including lifts of rotations that do not act on the thermal torus. Normal ordering intertwines the induced spin action on the entire local multiplet. The coarse bound \(|\kappa_N|\le N\) follows from the free AP gap already shown.

Fix any finite roster at mutually separated points with total field degree \(D\). Multiplying its normal-ordered polynomials gives finitely many ordinary unit-row monomials, whose total coefficient norm before physical scaling is at most \(C_{\rm roster}(1+N)^{D/2}\). This follows by counting the fixed number of partial pairings and using \(|\kappa_N|\le N\). Gauge singlets can be evaluated with fixed unit rows in the tree frame since the full polynomial is invariant there. Applying (S1) term by term bounds the absolute difference from the finite free Wick expectation by
\[
 C_{\rm roster}\,a^{-3D/2}(1+N)^{D/2}\eta_N=o(a^k)
 \qquad\text{for every fixed }k.
 \tag{S6}
\]
All internal pairs cancel in that Gaussian expectation, including at nonzero \(m_N\). Indeed for a full Wick matching with \(h\) within-insertion pairs, the subtraction sums over every subset of these pairs with total factor \((1-1)^h\); ordered Grassmann pairing signs agree with the same full matching. For even \(D\) the result is a finite signed sum of products of \(D/2\) **cross-insertion** contractions. Every physical contraction is bounded on the separated compact region and differs by \(O_{r,H}(a^2)\) from its four-space massless spinor kernel, by (S3) and the vanishing of the first Wilson correction off the diagonal. The total factor \(a^{-3D/2}\) is exactly \(a^{-3}\) per contraction. Odd \(D\) gives zero by parity on both measures.

Hence absolute pointwise, smeared finite-angle and generator bounds of order \(a^2\) hold on this one signed sequence for every fixed mixed roster of these local Wick polynomials on pairwise separated compact supports. The smooth continuum product is a spin tensor invariant under simultaneous translation and the induced Spin(4) action. Applying the same centered-cell quadrature and guarded finite differences to its smooth tests pays the full residual as above. Constants can depend on the finite roster, its mixing coefficients, the positive minimum separation and the compact envelope. This family contains quadratic gauge singlets and non-scalar spin multiplets as well as the odd cubic, whose distinct-color contractions made its normal ordering trivial. The specific scheme here handles internal on-site collisions within its defined composites. Gauge curvature, link derivatives, other prescribed mixing schemes, coincident points of *different* source slots and the interacting gauge trajectory require additional estimates.

A volume-independent alternative in (S5) uses the single dimensionless constant \(\kappa_\infty\) from the on-site infinite zero-mass Wilson inverse. Its defining Brillouin integral is finite (the singularity is at worst \(1/|p|\)) and its vector part vanishes by parity. This prescription keeps the same dimensionless Wick subtraction for all cutoffs and periods. At \(j=0\), (S2) and the free \(m_N\)-to-zero comparison sharpen (S3) to
\[
  a^{-3}|\kappa_N-\kappa_\infty|\le Cn^3(N^{-1}+N^{-2})=O(n^{-5}).
\]
Applying Wick's theorem now leaves either a cross-insertion contraction or, at every internal matched pair, the covariance **difference** \((\kappa_N-\kappa_\infty)C^{-1}\otimes I_3\). This follows from the same subset sum with the two different factors. After allocating the physical scaling to each pair, all terms containing such an internal pair are \(O_{\rm roster}(n^{-5})\); all others were covered above. The absolute and angular \(O(a^2)\) bounds and the nonzero cubic coefficient therefore hold also in this fixed scheme, with \(C_{\rm roster}\,a^{-3D/2}\eta_N\) in (S6). [Exact finite Wick and source-pin checks](verify_signed_ward.py)

The arbitrary-arity subset summation for a fixed full Gaussian matching is also [kernel-checked in Lean](WickMixing.lean). For a list of internal pairs with actual contractions \(c_i\) and prescribed contractions \(s_i\), the module enumerates all \(2^h\) subsets, proves that their scalar contribution sums to \(\prod_i(c_i-s_i)\), and proves exact cancellation when any one subtraction is matched. The elementary scalar laws are explicit parameters. This proves the scalar combinatorics after the fermionic full-matching sign has been factored out. The finite Gaussian sign check and the analytic estimates are separate. Lean 4.19.0, command `lean -t 0 WickMixing.lean`, exit 0. The three printed theorem dependency reports contain only `propext`.

## The same angular supplier at a fixed physical Ward calibration

Retain \(a=1/n,\ N=24n^8,\ \ell=24n^7\), and take \(0<g_N\le\exp[-\exp(N^5)]\). Now set the Ward separation to \(t=n\), so \(a t=1\) independently of the growing period. The [fixed-clock Ward proof](fixed_clock_ward.md) gives a simple original signed zero with \(n^4 m_{\rm WI,n}(g_N)\to-21/2\), using both physical projections, the current mixing column and the same \(3g_N^2\) normalization. Its bare mass belongs to \(|m|\le Bn^{-4}\) for fixed \(B>21/2\) eventually. This scale is much larger than \(N^{-4}\); the moving-clock theorem alone cannot justify this substitution.

Use [(M1)–(M3) of the mass-window comparison](signed_tensor_mass_window.md). Equation (M1) supplies the undivided all-row estimate throughout \(|m|\le1/2592\), hence at this root; (S6) still holds. For intersite contractions with \(rn\le|j|\le Hn\), the two terms in (M3) give
\[
 a^{-3}\|G^{\rm AP/P}_{N,m}(j)-G^\infty_0(j)\|
 \le Cn^3\!\left((1+|j|)/N+|m|/(1+|j|)^2\right)=O_{B,H,r}(n^{-3}).
 \tag{S7}
\]
The finite-volume term is \(O_H(n^{-4})\); the mass perturbation is \(O_{B,r}(n^{-3})\). This is \(o(a^2)\), which preserves the leading signed cubic angular coefficient for the same fixed test and the same \(45^\circ\) rotation. In particular the physical nonzero massless separated hierarchy and the bounds on \(T_n(LF_u)\) and \(T_n(L_a^{(k)}F_u)\) persist on the sequence calibrated at fixed physical separation. In the all-polynomial assertion the following choices of on-site subtraction matter.

* **Exact finite thermal subtraction.** Use (S5) with the actual bare \(m\) on this sequence. Each interior contraction cancels exactly in the free reference; (S7) handles all cross contractions. This gives absolute \(O_F(a^2)\) convergence to the massless separated Wick hierarchy as well as \(O_F(a^2)\) angular and generator bounds.
* **One volume-independent mass-dependent prescription.** Prescribe once and for all \(\kappa(m) I=G^\infty_m(0)\) from the dimensionless on-site infinite Wilson integral at the supplied bare mass. The integral exists even at \(m=0\) by the mass-uniform \(C/|p|\) symbol bound; parity makes it spin-scalar at each \(m\). With (M3) at \(j=0\), the physical leftover internal pair is bounded by \(a^{-3}|\kappa_{N,m}-\kappa(m)|\le Cn^3/N=O(n^{-5})\). All the preceding absolute and angular \(O_F(a^2)\) estimates therefore hold also with this single volume-independent prescription.
* **One volume- and mass-independent subtraction.** Using the fixed number \(\kappa(0)\) leaves \(b_n=a^{-3}(\kappa_{N,m}-\kappa(0))=O(n^{-5}+n^3|m|)=O(a)\) by (M3). Absolute convergence to the specified continuum Wick hierarchy is then bounded by \(O_F(a)\) for a general mixed roster. Its angular and generator bounds are still \(O_F(a^2)\): keep \(b_n C^{-1}\otimes I_3\) at every remaining internal pairing of the continuum comparison, and put \(S_0\) at all intersite pairs. This finite polynomial of smooth separated kernels is exactly Spin(4)-covariant at each \(n\), with uniformly bounded derivatives on the separated envelope. Replacing the cross kernels costs \(O_F(a^2)\), and a symmetric-cell quadrature and the full angular-generator argument work with this \(n\)-dependent covariant comparison. The odd cubic has distinct colors at each site, so it has no residual internal pair in any of these prescriptions.

This sequence holds the physical Ward clock fixed and uses a single signed regulator for all stated gluino-source tests. Its gauge coupling produces a Gaussian limit in the displayed sector. The physical interacting running trajectory, nontrivial gauge dynamics and the entire D10 source hierarchy do not follow.
