# Actual bare neutral quartet first weak candidate via L² parametrix and paired-source distance bound
Signed /root/np_coefficient_rg Dec28. New concrete attempt to improve previously accepted bare local Wick leading limit to its first strictly nonzero weak coefficient (not renormalized dimension-six finite part). Conditional on exact original positive paired two-label distance estimate and actual microscopic joint Gaussian curvature moments, to be independently checked. No alteration of gauge law, no physical condensate sign.

## 1. The correct L² supplier uses TWO singleton labels before pairing
Original Square blob d9abbdc1ba3f43b8fa719d4d302433128f12b480 Eq(1): for I consisting of one plus row at x and one minus row at y, expansion over subsets has only P(I)p0×2 (one isolated same-Weyl pair degree±2 vanishes by index4Z); on ν0 invertible \(T_\epsilon/p0\) is the corresponding opposite-type normalized centered covariance block. Thus \(\sum|T_\epsilon/p0|²=2P(I)/p0\) pointwise. Vary the finite color/spin half-form rows to bound the full matrix norm; original gauge normalized \(L²(p0)\) norm of G_xy is controlled by \(\int P(I)d\mu/Z\) with those TWO label centers, NOT a 4-slot nearest distance with duplicate same-site partners.

Exact primary Variation12bdbf… §§2–4 before the final square-root split scales initial paired label radius as \(y^{-\epsilon}M_{N-l_i,N}^{\theta}\), \(\theta=3-2\epsilon=2p,\ \epsilon=10^{-9}\), p=1.5−ε; exact (3) single paired occurrence weight3, (5) final radii, §4 full positive paired scalar/occupation bound. This is specifically the pre-square-root P(A) estimate, not deriving L² from final undivided L¹ inequality alone. For two distinct label sites x,y, obtain
\[
 \mathbb E_{p0}\|G_{xy}\|^2 \le C_{t,d} y^{C\epsilon}(1+d(x,y))^{-4p}
\]
within the physical cap, by same unrounded lengths and delay. Need check exact ε prefactor in primary; any fixed small Cε works. Same-site norm bounded by \(Cy^{C\epsilon}\); one prescribed flag gains e^-S^1.5 (paired estimate may actually give squared gain) with no distance needed at coinciding root. Fixed t,d before cutoff as original. On accidental zeros original positive paired scalar may be nonzero, while p0 normalized inverse not defined there; L² estimate on invertible p0-law still valid by inequality ≤ full P. To conclude raw quartic full leading coefficient need either accidental ν0 zero-rank gauge subset of zero original unnormalized measure or separately bound its undivided P contribution through the same parametrix, not silently discard it. Outside ν0 neutral quartet zero by rank selection.

## 2. Axial local chart sharper R dependence
For actual fine ball of radius \(2R\), all plaquettes chord≤t on original good event; use lexicographic ordered-coordinate tree from x. Gauge transform links by these tree path products. Comparing a tree path to its adjacent endpoint path sweeps at most C(1+|v-x|) elementary plaquettes (commute that adjacent step across each subsequent coordinate chain once), not R². Each transformed link hence obeys chord≤Ct(1+distance from x), even without abelianizing, by triangle/product estimate for conjugated plaquette differences. In local logs \(A_e\) the same bound holds when Rt small. Complete outside ball can be set flat in this gauge while keeping all plaquettes near boundary within C Rt of I, so uniform overlap Wilson H gap remains; exponential sign locality compares original and patched D within inner ball at error e^-cR. Taylor along patched link logs, analytic spectral resolvent (actual admitted H gap), gives anchored bounds
\[
 |\delta D(v,u)|\le Ct(1+|v-x|)e^{-cd(u,v)},\qquad
 |D-D_0-D'_0[A]|(v,u)\le Ct²(1+|v-x|)^2e^{-cd(u,v)}
\]
inside ball with local moment costs and true tails; derivative coefficients from actual literal overlap D, not a continuum substitution. This local chart improvement is useful independent of L² Green calculation; choose \(R=y^{1/4}\) and t=y^-1/2 S, so Rt→0.

## 3. Two-step local L² parametrix
Let T_U be ordinary inverse on invertible index0; centered G differs by fixed onsite and C^-1. L² bound from §1 is \(\|T_U(u,x)\|_2\le C y^{C\epsilon}(1+d(u,x))^{-2p}\) incl onsite (absorb contact). Gauge transformation preserves this norm. Free T_0 counting AP kernel satisfies dyadic inverse bound \(C(1+d)^{-3}\) and discrete first difference −4, prior independently accepted bare Wick note. Truncate free row Q_R to ball around x with smooth transition at R/2..R. Exact Q_R D_U=I+E_bd+Q_RδD, with E_bd per coefficient \(CR^{-4}\) on annulus for x-row (and rows u within inner R/4), exponential tails. For such u the far inverse L² norm R^-2p and annular volume R⁴ give boundary error \(C y^{C\epsilon}R^{-2p}\).

On good event use deterministic patch D difference bound from §2; Minkowski on actual p0 expectation and L² inverse bound yields for u within R/4:
\[
 \|T_U(u,x)-T_0(u,x)\|_{2,good}
 \le C y^{C\epsilon}\left[
 R^{-2p}+t\sum_v(1+d(u,v))^{-3}(1+|v-x|)^{1-2p}
 \right]
 \le C' y^{C\epsilon}\left[R^{-2p}+t(1+d(u,x))^{2-2p}\right].
\]
The ordinary counting convolution follows by regions v near x, near u, far shells; exponent 3+(2p−1)>4, hence decay 2−2p≈−1. Period cap harmless at R≪ fine box.

Apply x-row parametrix again, now replace T_U in perturbation term by free T0. Inner v≤R/4 error bounded
\[
 C y^{C\epsilon}[t² R^{4-2p}+t R^{2-2p}],
\]
using radial sum of r^3 r^-3 ×t r ×t r^{2−2p}. Outer v≥R/4 tail of original term with L² T_U and of linear free term bounded same \(Ct y^{C\epsilon}R^{2-2p}\). Boundary \(Cy^{C\epsilon}R^{-2p}\). Second-order remainder of D multiplied by two free kernels at x costs finite radial log/power at most \(Ct²(1+\log R)\) (r^3 r^-3 r² r^-3=r^-1); exponential tails in local derivative harmless. Hence for R=y^{1/4}, t=y^-1/2 S and tiny ε,
\[
 T_U(x,x)-T_0(x,x)
   =-\sum_{u,v}T_0(x,u)D'_0[A]_{uv}T_0(v,x)
       +o(g)\quad\text{in }L²(p0)\text{ on good event}.
\]
Numerically boundary R^-3≈y^-3/4; second \(t²R≈y^-3/4 S²\); both o(y^-1/2)=o(g). The bad event finite union of O(R⁴) microscopic flags gains superpoly on the actual paired word controlling local L², so its contribution to squared norm is o(g²), with original denominator. Do not use bare p0 probability alone to control inverse square; use paired source with the actual flagged union before gauge average. Exact all-rank cofactor use needed for any singular original configurations as §1.

## 4. First weak coefficient IF the actual normalized local curvature law is supplied
The linear term uses the finite chart logs A from actual rooted gauge plaquette paths. For fixed radius, their normalized A/g weak limit is the actual joint finite-list centered Gaussian linear curvature law of the original fine microscopic measure (need exact supplier; not an arbitrary product gauge law). Tail uniform in cutoff in L² at first order follows if every actual fine plaquette has E|log U_P/g|²≤C uniformly in location (original fixed-volume history, no hard conditioning required). By Minkowski and tree strip of O(|v|) plaquettes the corresponding local \(A_v/g\) bound is C(1+|v|), with good chart restriction and possible near-log constants. Then the linear convolution tail beyond fixed K contributes ≤C/K in L² after dividing g: two free kernels r^-3 each, log A~r, measure r³, total r^-2. Thus take cutoff-first for fixed K, then K→∞, without requiring a growing-patch Gaussian convergence or extrapolating finite-profile moments. The resulting ordinary literal linear response \(\mathcal G_1\) is a square-integrable linear Gaussian functional on the free microscopic gauge field curvature. Local centered free G=0 by previous signed odd-momentum symmetry. Therefore actual gauge p0 mean
\[
 \mathbb E_{p0}\|G_{xx}/g\|² \to \mathbb E_{\rm flat}\|\mathcal G_1\|² .
\]
On the first grade its color transfer is antisymmetric (one adjoint generator), so exact cone above implies \(A_U/g²\to-4\|\mathcal G_1\|²\) in mean and \(B_U/g²\to+2\|\mathcal G_1\|²\) in the raw fixed phase, provided same all-rank scalar extension. Strict positivity of the Gaussian norm needs explicit nonzero literal overlap linear response; gauge invariance kills longitudinal but transverse response expected from mixed local bilinear/fermion gauge-current loop with universal soft nonzero log. Need derive rather than assume. No claim yet of actual coefficient until these three suppliers (paired radius bound, local Gaussian/plaquette L², literal nonzero) are checked.

Even if successful this computes a **divergent unsubtracted bare scalar lower coefficient** at order g², not a positive renormalized neutral primitive. Original source scalar ledger must remove this and all subsequent necessary identity/lower scalars to physical a^6 precision before taking the actual fixed field mean. It may explain why raw local positivity saturating a color relation at first weak order is not an intrinsic neutral NP effect.


## 5. New all-rank square-root-amplitude parametrix: resolves accidental zero strata without inverse
Use the abstract algebraic GW lift and positivity continuity of companion np-dim6-bare-neutral-color-quartet-quaternionic-cone-dec28.md §2. At index0 define a **matrix amplitude** H_U, not a probability-normalized inverse, as follows. If p0>0, \(H_U=\sqrt{p_0}\,D_U^{-1}\) in the original raw Berezin convention (right multiply fixed C^-1 and subtract \(\sqrt{p_0}\) diagonal when forming the centered opposite-chiral amplitude). If an index0 kernel has balanced quaternion multiplicity m per chirality, use same auxiliary D_ε=(1−exp(εL))/2 on the kernel with quaternionic isometry, original D outside, and original fixed Pf orientation. Kernel complex dimension4m, Pf(CD_ε) scales as ε^{2m} times nonzero positive constant, so \(\sqrt{p_\epsilon}\sim\epsilon^m\). The inverse on kernel scales as ε^-1, hence limit
\[
 H_U=\lim_{\epsilon\downarrow0}\sqrt{p_\epsilon}\,D_\epsilon^{-1}
\]
exists: for m=1 finite matrix on the two balanced kernel components, m>1 zero, ordinary p0>0 outside. Choose a measurable deterministic quaternionic basis/isometry L by coordinate Gram-Schmidt (norm and cofactor conclusions independent its arbitrary orientation); this is algebraic, not varying physical gauge links. On ν≠0 set H=0, consistent with neutral paired four-letter coefficient zero and p0=0.

Then at EVERY original admitted U,
\[
 D_U H_U=\sqrt{p_0(U)}I
\]
on index0 (homogeneous on its singular stratum), and same zero equation off index0. More importantly for any fixed opposite chirality rows at x,y, the exact Square Eq(1) identity for invertible D_ε and polynomial continuity of the paired coefficient give the squared norm of the corresponding centered \(H_U\) row pair exactly a fixed multiple of ORIGINAL unnormalized P(I) at D_U. The same polynomial limit of the color-contracted A,B Wick formulas gives the full original A,B at every rank as quadratic forms of centered H, not merely the p0-law part. This follows because all quartic expressions are p_ε×quadratic normalized inverse and therefore are quadratic in H_ε, whose limit exists. For rank loss≥8 the neutral quartet and H both zero. No need the accidental singular gauge subset have zero measure; no normalized inverse defined there; no lower Pf assumption.

Run §3 parametrix on H in the genuine Hilbert L² space of ORIGINAL unnormalized gauge/history measure \(d\mu/\mathcal Z\), NOT L² of an inverse divided by p0. Pair estimate §1 applies directly to its norm by Square and all-rank limit. Right side of D H equation is \(\sqrt{p_0}I\) and its L² norm is one. The free comparison is \(\sqrt{p_0}T_0\), and the exact first term is \(-\sqrt{p_0}T_0 D'_0[A]T_0\). Every bound in §3 now holds with H and \(\sqrt{p_0}\) factors rather than normalized T, using the SAME original absolute paired-source estimate for bad event. After subtract centered contact, local free term zero. This shows that possible singular-stratum contribution to the actual raw quartet also has o(g) amplitude error relative to the linear term (which is zero on p0=0 by its explicit √p0 factor); no need positivity measure for an inverse. The main linear term norm equals ordinary actual p0 gauge moment of the normalized rooted log response, so §4's fixed-list Gaussian/linear-response suppliers still suffice. This is an exact all-rank cofactor parametrix construction, independent of admitted near-invertible chart. Need verify actual Pf orientation/Words scaling and Square compatibility on auxiliary algebraic D_ε (it obeys same GW quaternionic occupied projection, no alteration of actual gauge probability law). This new step addresses the last singular contribution gap in §1; no renormalized primitive scalar value asserted.


## 6. Explicit nonzero literal linear response by universal infrared logarithm of the local mixed current bubble
No high-momentum numerical quadrature needed to show strict coefficient. On flat microscopic lattice (unit lattice spacing) let \(D_0(p)\) be literal overlap free symbol, \(D'_0(p+k,p)[A^a_\nu]\) literal one-link additive gauge derivative. The independently verified overlap denominators/analytic vertices give \(D_0(p)=i\not p/2+O(p²)\), \(D_0^{-1}(p)=-2i\not p/p²+O(1)\), and the one-A vertex has nonzero canonical leading \(γ_\nu T^a/2\) times fixed conventional phase, plus \(O(|p|+|k|)\). Lattice site/midpoint phases likewise 1+O(k). Consider the spin-color trace against \(\gamma_\mu T^b\) of the linear same-site inverse term at gauge Fourier momentum k,
\[
 \int_{\mathrm{BZ}}\frac{d^4p}{(2\pi)^4}
 \operatorname{Tr}\{\gamma_\mu T^b D_0^{-1}(p+k)
      D'_0(p+k,p)[A_\nu^a]D_0^{-1}(p)\}.
\]
Centering multiplying by C^-1 and onsite contact doesn't affect nonzeroness of the matrix response. At k→0 separate fixed small ball and its exterior. Exterior analytic in k. Inside, difference from leading continuum spin/vertex integrand gains one power of |p|+|k|; its second Taylor derivative is locally integrable (degree≥−3), while the leading continuum bubble's second derivative has degree−4. More explicitly split |p|≤C|k|, where correction contributes O(|k|³) after volume and local pole integration, and annulus |p|≥C|k| where fixed derivative Taylor with one improved power sums without log. Thus no other term can cancel the leading nonanalytic coefficient proportional to k² log|k|. This uses exact analytic overlap vertex and no-doubler bound only at flat.

Choose k=k e4, \(\mu=\nu=1\) transverse. Ignore the common NONZERO spin slope/vertex/color constants. The leading gamma numerator is
\[
 \operatorname{tr}(\gamma_1(\not p+\not k)\gamma_1\not p)
   =4(2p_1²-p²-p_4 k)
\]
over \(p²(p+k)^2\). Expand on annulus |p|≫|k|. Coefficient of k², times p⁴, has angular mean
\[
 4\left[\frac12+4(2/24-1/4)+2(1/4)\right]=4/3 ,
\]
using \(\langle p_1²/p²\rangle=\langle p_4²/p²\rangle=1/4\), \(\langle p_1²p_4²/p⁴\rangle=1/24\). It multiplies \(\int d^4p/[(2π)^4p^4]\sim\log(1/|k|)/(8π²)\), hence is strictly nonzero. Color trace \(\operatorname{Tr}_{ad}T^aT^b=-C_A\delta_{ab}\), nonzero. No assertion of sign beyond nonzero. Therefore the actual literal local inverse linear map is nonzero on an open transverse gauge momentum neighborhood. (Analytic local polynomial terms cannot cancel its k² log|k|, whether or not a local analytic constant/transverse jet happens to be present.)

The diagonal linear term kills a pure gauge perturbation exactly: \(D'_0[[\eta,\cdot]]=[\eta,D_0]\) by literal gauge covariance, so inverse response is \([\eta,D_0^{-1}]\); at equal site x this is zero since free on-site inverse is color scalar, and centered free value zero. Thus the result is independent of linear rooted chart gauge part and can be evaluated via the actual leading Gaussian gauge curvature law. That ordinary free covariance has strictly positive variance on transverse nonzero momentum modes, so the nonzero matrix response has \(\mathbb E_{\rm flat}\|\mathcal G_1\|²>0\). This final nonzero argument requires only the earlier actual literal free Dirac slope/vertex and leading curvature Gaussian law (not a continuum interacting comparison at high external p). The remaining actual probabilistic supplier is the exact normalized fine plaquette uniform L² moment and joint finite-list law under original p0 (and paired source distance/constants already indicated). No claim of physical dimension6 VEV.


## 7. Exact paired radius pin from primary
Read full Variation12bdbf486f0432f8c14c37b4f4e2107536bf0b27 §§2–4. §2 explicitly defines initial bilinear for EACH paired coordinate \(F_i\) of Sites, weight3 charge2, first row opens C_j L^-3/2, so one half-form label at each position x,y is the correct P(I), not four separate coordinates. §3 (5) controls each label at radius \(y^{-\epsilon}M_{N-l_i,N}^{\theta}\), theta=2p, through all scalar extractions; scalars bounded at final radii and summable. §4 removes original u_t, bounds remaining absolute exponential/packing and complete positive line evaluation at fixed t,d. It then applies paired identity and takes square root only for the SINGLETON T estimate. Before that split, each positive paired scalar coefficient on sublist A divided by Z is bounded by C times product of its inverse radii. For I=two opposite labels, divide the whole paired bound by both positive radii directly:
\[
 b(I)\le C y^{2\epsilon}M_{N-l_x,N}^{-2p}
                           M_{N-l_y,N}^{-2p}.
\]
At same-site labels choose l=0; else use primary maximality comparison \(M^{-p}\le y^{\epsilon/2}d^{-p}\) after delay, giving explicit bound \(b(I)\le C y^{4\epsilon}(1+d(x,y))^{-4p}\) within cap. With one event, include its radius \(y^{-\epsilon}\exp(2S_N^{3/2})\) and all event/coordinate distances; local G bound with flag can drop distance and gains \(C y^{5\epsilon}\exp(-2S_N^{3/2})\) (or decrease exponent harmlessly). This is an actual positive paired NORM supplier BEFORE the final singleton square-root inequality, not Jensen on an L1 source. The H matrix L² norm from Square Eq(1) is therefore \(C y^{2\epsilon}(1+d)^{-2p}\) after finite color row sum. This explicit small exponent pays §3 R=y^1/4 estimates with huge margin. Exact source pin now fixed; independent audit requested of using §4 pre-split paired positivity and all-rank H scaling.


## 8. Reproducible exact leading coefficient in original literal microscopic kernel units
Actual normalized plaquette second-moment supplier now pinned in companion np-dim6-bare-microscopic-curvature-pair-Gaussian-leading-supplier-dec28.md §4, exact primary Moments3ba214df5fb8784b392252b6ff4ea6bbcd7d7dc8 §2(2) scaled RAW face variance3/2 and original p0 pressure comparison + fixed translated pair extension. Uniform individual second moments suffice for rooted path-tail, no growing-patch convergence. Thus define the fully explicit finite ordinary lattice coefficient using the ORIGINAL literal free overlap symbol and one-additive-link gauge derivative D1:
\[
 {\cal R}_\nu^b(k)=
 \left[\int_{\rm BZ}\frac{d^4p}{(2\pi)^4}
  D_0^{-1}(p+k)\,D'_{0,\nu,b}(p+k,p)\,D_0^{-1}(p)\,C^{-1}
       \right]_{+,-},
 \qquad
 K_*=\sum_b\int_{\rm BZ}\frac{d^4k}{(2\pi)^4}
       \frac{P^T_{\nu\rho}(k)}{\sum_\mu4\sin²(k_\mu/2)}
       \langle {\cal R}_\nu^b(k),{\cal R}_\rho^b(k)\rangle_q .
\]
Here gauge Fourier lattice midpoint or site phase and transverse projector use the SAME unit link convention of D1 and original free curl covariance (Moments forward row). Quaternion inner product includes the color block Hilbert norm as in raw cone. If physical Words adds a common two-slot phase, use its square consistently, norm unaffected. Overall minus of inverse first variation irrelevant to \(K_*\). The actual microscopic connection/g normalization matches this free covariance by primary scaled raw face (log vector/g≈−√β q, common sign). Gauge gradient response kills the longitudinal component exactly. Integral finite even using bounded R near small k: \(D_0^{-1}(p+k)D_0^{-1}(p)\) uniformly L¹ in p by Cauchy–Schwarz, no doublers and local analytic vertex; outer factor |k|^-2 integrable in4. Strict \(K_*>0\) by §6 transverse mixed current bubble. This exact integral is neither a finite midpoint estimate nor normalization fitted to physical field.

If independent audit accepted §§1–8 in actual fixed-period source scope, the ORIGINAL unsubtracted same-site neutral four-spin scalar has true leading \(A_{6,N}/g_N²\to -4K_*\), \(B_{6,N}/g_N²\to2K_*\), \(X_{6,N}/g_N²\to -6K_*\) in raw convention of cone, because color linear response is purely antisymmetric. All-rank H removes accidental zero-stratum contribution by o(g) amplitude bound, and square expansion in same original Hilbert norm proves the limits. This is a real uncentered bare scalar datum at first weak order, but physical renormalized means differ by \(a^{-6}\)-scaled original local scalar compensations through every necessary weak order. Neither strict negative raw X6 nor first color-cone saturation implies sign of the fixed physical mean. No score or flat assertion.


## 9. Leading actual original scalar-record coefficient (conditional same bare theorem)
The bare datum would also identify the LEADING numerical subtraction in the original one-root scalar ledger, not just a raw covariance. Insert the literal local neutral A6 (or B6) as one even marked root at original microscopic N, keeping all its actual compact field/identity extractions and signed exceptional packing. At each descending step write its scalar extraction exactly outside the remaining normalized marked array. After reaching a fixed retained physical reference t0 before final vacuum integration, let S_N be the algebraic sum of ALL extracted scalar coefficients in the ORIGINAL source convention (one nilpotent mark, no products of two marked labels), and let U_N be the surviving full nonconstant array. This is the same Local(2)/Columns weight≥3 total-root/Short Lemma1(c) distinguished-label mechanism: the raw mark has initial fixed slot degree4, actual cost ≤P_N; principal nonconstant root decay C_j L^-3 with NO child factor, subleading interactions one-hit small and all scalar restorers retained. Early reference at fixed t0,d costs finite constants only. Hence \(\|U_N\|_{\rm tot}\le P_N M_{t0,N}^{-3+\epsilon'}\), and exact actual normalized fixed-reference vacuum bound yields \(\omega(A_{6,N})=S_N+\omega(U_N)\) with \(\omega(U_N)=o(g_N²)\). One may retain all compact nonconstant readings at that reference; every old positive-weight mean is finite in those units and the same total-root bound applies. No assumption they vanish in finite AP sector.

Consequently under the bare leading coefficient proof, the ORIGINAL extracted scalar records satisfy
\[
 S_N^{A}/g_N²\to-4K_*,\quad S_N^{B}/g_N²\to2K_*,\quad S_N^{X}/g_N²\to-6K_*.
\]
If the declared renormalized local field convention subtracts S_N then the counterterm sign is opposite this scalar record; retain exact convention. This gives a concrete actual leading uncentered scalar subtraction in the original one-mark ledger. It STILL is not the a^6 finite part: after physically scaling a dimension-six local source, this is a divergent \(g_N² a_N^{-6}\) piece; controlling its leading constant leaves arbitrarily many larger-than-a^6 scalar terms. Exact #1053 finite-part inverse plus true original scalar records at full precision remain necessary to determine fixed neutral primitive mean. No scale-dependent choice of normal product or shifted scalar scheme used in this implication.


## 10. Optional actual p0 local probability consequence (not volume surgery)
If using the bounded-Lipschitz fixed-list rooted plaquette Gaussian law from the same Moments pressure proof, in addition to its quadratic moments, the normalized local opposite-Weyl inverse norm \(||G_{xx}||/g\) converges in distribution under the actual p0 gauge law to \(||\mathcal G_1||_q\). Indeed fix a finite root radius K and use the actual joint bounded-Lipschitz source law of its finitely many normalized faces (norm of the real linear response is color invariant); UI is not needed for the bounded test, but the L² tail and parametrix remainder remove K by Chebyshev. On invertible p0>0, the H L² error is exactly the p0 L² error of normalized inverse after dividing H by √p0; singular contributions are separately controlled in the full quartic proof. Since \(K_*>0\), the limiting Gaussian matrix norm is nonzero with positive probability, so for some fixed c,p>0 original p0 probability of \(||G_{xx}||≥cg\) tends ≥p. This is microscopic at fixed physical period cutoff-first (limit local coefficient independent of d), not a uniform lower of a physical coarse exterior determinant frame or charged defect saturation. No inference to U1 nonzero ξ, spectral gap or primitive physical VEV.


## 11. Exact primary Words simplification of the all-rank H lift
Read primary Words72170af7001bbbb355ebe1409d7f09eb4df5b1f1 §§1–2 (1)–(3),(5). It gives D=P_+Π+P_-(1−Π), \(C=-J_{\rm spin}\Gamma\), both projections quaternionic, and explicit mixed paired block
\[
 D_c=\begin{pmatrix}c² I&cs I\\-cs I&c² I\end{pmatrix},\quad
 (D_c^{-1}-1)C^{-1}=
 \begin{pmatrix}0&(s/c)J\\(s/c)J&0\end{pmatrix},\quad p_c=c²,\quad s²+c²=1 .
\]
Here source-order centered two-slot normalized is +(s/c)J; physical centered field word has i² flip, four-letter i⁴=+ so quadratic norm formulas unchanged. On an index0 accidental kernel, Words decomposes it into an equal number m of EMPTY plus pairs and FILLED minus pairs (rank mismatch zero). Choose any quaternionic isometry pairing these; replace the original zero block with the displayed mixed c>0 block by filled columns (cI,sI). Keep all other exact blocks untouched. This produces an invertible algebraic Π_c with the SAME original occupied word formulas, p_c overall \(c^{2m}p_{\mathrm{rest}}>0\); no need a general Pf eigenvalue orientation proof or physical H(U) deformation. As c→0, \(\sqrt p_c D_c^{-1}\) has finite limit (mixed part scales c^{m−1}, rest c^m), exactly as §5. Square (1) applies to EVERY such algebraic quaternionic occupied projection, and full centered word coefficients are continuous in the paired wedge/c polynomial. Thus H's all-rank paired-norm and A/B cone limits are rigorously source-pinned to actual D and p0. This is simpler than the abstract exp-L lift and directly uses original phase/zero-block theorem. D H=√p0 I follows by taking limit in algebraic inverse identity; at nonzero index set H=0 and neutral integer-zero quartet vanishes by Words(5). This resolves singular-rank premise with original exact primary block identities, subject to peer audit of L² use, not gauge perturbation/measure change.


## 12. Independent literal free-overlap linear transverse trace formula and numerical diagnostic
The nonzero proof §6 can be checked directly in exact microscopic overlap symbols without external continuum fit. Put \(W(p)=b+iγ·s,\ b=3-\sum\cos p,\ s_\mu=\sin p_\mu,\ \omega=\sqrt{b²+s²}\), D=(1+W/ω)/2, \(D^{-1}=1-iγ·r\) with \(r=s/(\omega+b)\). For midpoint additive antihermitian color generator factored out, \(W_1(p+k,p)=-i\sin\theta+γ_\nu\cos\theta\), \(\theta=p_\nu+k_\nu/2\), by differentiating the literal nearest Wilson forward/backward hopping. With \(V=W/\omega\), exact sign divided difference between ±ω free bands gives
\[
 D_1=\frac{W_1-V(p+k)\Gamma W_1\Gamma V(p)}{2(\omega(p+k)+\omega(p))}.
\]
Since \(D^{-1}V=2-D^{-1}=\Gamma D^{-1}\Gamma\), the scalar matrix product \(D(p+k)^{-1}D_1D(p)^{-1}\) is its odd-Clifford part
\[
 \frac{\operatorname{odd}[(1-iγ·r')W_1(1-iγ·r)]}
      {\omega'+\omega},\qquad r'=r(p+k).
\]
Consequently trace with γµ (color generator still factored) is EXACTLY
\[
 {\cal T}_{\mu\nu}(p,k)=\frac4{\omega'+\omega}
   \{\cos\theta[(1+r'\cdot r)\delta_{\mu\nu}
                   -r'_\nu r_\mu-r_\nu r'_\mu]
           -\sin\theta(r'_\mu+r_\mu)\}.
\]
At k=0 this is the integrable periodic total-derivative constant-link response, whose infinite-zone integral vanishes by pure gauge/shift (finite AP midpoint sums approximate it but not exactly zero because toron). Near p,k=0 it reduces to −2 times the continuum gamma bubble used in §6, so the transverse µ=ν=1, k along e4 coefficient of \(k²\log(1/|k|)\) is \(-8/(3·8π²)=-1/(3π²)\), nonzero. This is a second explicit exact nonzero supplier with the actual literal D1 matrix, not a soft vertex assumption. Difference to leading continuum second derivative is integrable as in §6.

Portable JS check_np_bare_overlap_linear_transverse_trace_dec28.js evaluates the exact displayed scalar integrand on all-axis AP midpoint meshes N=16,32,64 with k equal integer mesh shift. At fixed k=π/2 integrals −.0427613348,−.0427712290,−.0427713673; k=π/4 −.0227491362,−.0228261905,−.0228282073; k=π/8 −.00921117505,−.00920205837,−.00922313686; k=π/16 at N32,64 −.00319182861,−.00320281482. k=0 midpoint defects −.00121729488,−.000281439026,−.0000690235813. The subtracted divided-by-k² differences N64 at k=π/8,π/16 are −.05936036,−.08128498, slope in log near −.03163 consistent with analytic −1/(3π²)=−.03377. These are finite floating diagnostics, not bounds on continuum K_* or physical VEV. Strict nonzeroness is the analytic annular coefficient, not numerical extrapolation.


## 13. Independent narrow receipt and explicit bad-event convention (Dec28 06:39 UTC)

944_ward_scope independently ACCEPTS integrated §§1–3,5,11: exact Square d9abbdc(1) on two opposite definite-chirality singleton labels, index0 singleton P=0, four-subset sum =2p0P(I); Variation's pre-square-root paired radii give the stated y^{4ε}d^{-4p}, not duplicate physical partners. Exact Words mixed c block gives finite square-root amplitude H with polynomial continuity on every index-zero rank, D H=√p0I; no gauge deformation or Pf lower. Boundary, convolution, and quadratic Taylor error exponents all verified o(g), with actual two-ball patch and exponential D tails, flagged H bound before gauge averaging. Earlier independent raw face covariance ACCEPT applies to the same primary Moments donor. The linear chart response is defined as zero on the bad event. For each fixed radius K, removing that event from the finite normalized face covariance costs o(1), by actual uniform integrability of the quadratic moments and the original union flag probability; the growing-tail bound then uses the uniform individual raw face second moments. Never divide the bad event probability by the Pfaffian or by a new partition.

New portable floating direct Clifford replay check_np_bare_overlap_linear_trace_Clifford_dec28.js constructs actual D1 from the divided difference and multiplies the full Clifford algebra at 32 pairs of p,k and all 16 µ,ν combinations. All 512 tests agree with §12's traced expression to maximum 4.45e-15. This is only a matrix-expression verification, not a rigorous integral quadrature; strict K_*>0 uses the analytic k² log coefficient already derived.

The remaining independent narrow checks are the exact color cone/four-letter contraction phase and §9's raw extracted scalar record. Even if both pass, this theorem concerns original unscaled, unsubtracted scalar, with the specified fixed physical-period cutoff-first scope, and does not determine the renormalized finite part or any sign of the physical dimension-six primitive VEV.
