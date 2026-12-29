# Remove the high-field power loss on the original increasing-ratio schedule: exact conditional NP log rate (Dec29)

This supplements the independently reviewed coarse estimate in twist-comparison-conditional-NP-arrow-UV-flatness-original-normalization-dec29. It uses the actual original increasing-ratio schedule and the primary proofs of the I_l bounds, not an arbitrarily retuned normalization. Under those existing exact source hypotheses the high associated cohomology amplitudes have two-sided subpower bounds, sharpening the log-rate interval to the limit -8pi². ξ≠0 still needed for nonzero induced extension; no prefactor, raw Q2 or instanton calculation.

Pins: Columns 0af3494e8e99bbc22130965f8848da43fbe0af50 §3 (4)–(8),(10), Short 405ee400d23b32b4ea4bdf69bd671c8a1e94a5e2 §1(1)–(4), Theorem1(9), Symmetry 3d37f7dc1b91786a7556e9a66f32785911267f97 Lemma3(a) proof §4 and Theorem3; Common original schedule and increasing indices as in overlap_schedule_common_dec26.md. The actual schedule parameters J_s increase without bound along the same retained trajectory; no new plateau or altered ratio is selected in this argument.

## Inverse bound for arbitrary small loss is explicit in original Columns

Original Columns (8) first line is
   ||L_{s,i}|| <= C_{δ,I} M_{i,s}^{bar w−4+δ}
for every fixed δ>0 and fixed eligible list. The proof of (10) assigns each step
   ||L^{-4} M_s^{-1}|| <= L^{bar w−4+1/(100j)}
by taking L(j)^{1/(100j)} above the stated pre-ratio constants for all eligible orders and list lengths through j. This is a simultaneous choice for the original schedule, not a choice after δ. Eventually 1/(100j)<δ, so only finitely many earlier steps contribute a constant independent of the later endpoint. Short(9) gives ||E_l||+||E_l^{-1}||<=P_l^C with log P_l=O((log log x_l)^3)=o(log M). Symmetry Theorem3 gives I_l=a_r^-4 L_{l,r}^{-1}E_l at the same fixed reference r. Therefore on fixed order w the original I_l inverse satisfies
   ||I_l^{-1} V|| <= C_δ M^{w−4+δ}||V||
for every δ>0, after absorbing the single endpoint subpower factor. Passing to exact fixed complements and physical normalized pair projection costs bounded constants only. This is already in the cited original proof; the earlier Ring(5) stated a convenient fixed epsilon version, not the strongest source dependence.

## Direct top bound for arbitrarily small loss on the same schedule

Repeat the original Symmetry Lemma3(a) proof, on a FIXED finite engineering cutoff and only the top total-weight quotient. The triangular coefficient rule for one step is in Columns(4),(6). It preserves or lowers total field+profile derivative order; a path that drops below top can never return to top, so ignore such paths for this bound. On a fixed total top weight W any non-diagonal step strictly decreases the underlying field weight (and raises profile derivatives), hence the number of such steps is bounded by a constant depending only on W. The remaining diagonal step factors of the form L^{-w}(H_w+Δ_s) obey Columns(5), ||Δ_s||<=C_W L(j)^{-9/10}, in a fixed type norm for all eligible j (the fixed norm conversion is not a new per-step changing constant). The actual H_w entries are (t_s/t_{s+1})^n(h_s/h_{s+1})^k; t decreases and h increases on the original schedule, so the norm of any ordered product is bounded by the maximum fixed n power of t_r/t_l, with the h factors at most one. This is precisely the telescoping power estimate of the Symmetry proof; it does not assume Δ commutes with H. Indeed each H_w+Δ has norm bounded by (t_s/t_{s+1})^{n_max}(1+C_W L(j)^{-9/10}), and any individual lower step costs no more than the same multiplicative loss. The same fixed maximum n works across the finite lower weights.

The original choice in Columns(10) takes L(j)^{1/(100j)} above the pre-ratio constants (including the factor 2 from the preceding scaled matrix inverse estimate). Thus L(j)→∞ on the same schedule as j→∞. For the directed product of these direct step losses, for any δ>0 there is a fixed j_δ so
   1+C_W L(j)^(-9/10) <= L(j)^δ
for every j>=j_δ. All earlier levels are finite and cost one constant. Hence the full product of direct multiplicative losses is M^{o(1)} (bounded by C_δ M^δ for every δ>0). This is exactly the same proof strategy as Columns(8) and requires no family of newly chosen ratios or field coordinate maps. The polynomial number of possible positions for the finite number of lower hops is subpower since the number of steps is at most log M/log3. The actual t_r/t_l<=C x_l^{1/2}, with x_l<=C(1+log M), and the fixed P_l factors are subpower too.

For completeness the derivative placement cost is the one already stated explicitly in Symmetry Lemma3(a). In fixed physical profile units, for a path whose underlying weight drops from u_{i−1} to u_i at s_i, with extra derivative index β_i (|β_i|≤u_{i−1}−u_i), the engineering scalar factor is bounded by
   a_l^{u_0} prod_i a_{s_i}^{-(u_{i−1}−u_i)+|β_i|}
       <= a_l^{w'+|beta|},    beta=sum_i β_i.
Here a_{s_i}>=a_l, all exponents are nonpositive, and total weight is w'+|beta| (initial existing E_l profile derivatives add their exact factor a_l^{|delta|}). This is the original engineering bound, not a new claim about an arbitrary untyped derivative matrix. All extra P_l polynomial factors occur only at the finite lower hops and endpoints. Combining with the subpower ordered products above in the original Symmetry formula for I_l yields
   |(I_l u)_{w',beta}| <= C_δ M^{4−w'−|beta|+δ}||u||
on the fixed top quotient, for every δ>0 on that SAME schedule. No offgrade comparison or actual generalized normalized frame is inferred. The direct proof in Symmetry fixed ε=1/100 for clarity; its only scale-loss estimates are the subpower factors just reviewed, so replacing this convenient exponent by arbitrary δ does not require changing the construction. Projection to the fixed top physical cohomology line costs a fixed norm constant.

## Exact log rate of the actual induced coefficient

Apply these two arbitrarily-small-power estimates in the prior accepted physical line-amplitude argument, with the same exact filtered embedding F_l=I_l i_l, norm-one diagonal cohomology representatives x_l,y_l, fixed physical generators x_*,y_*, and μ_{x,l},μ_{y,l} defined by their associated maps. The fixed normalized coordinate maps and cohomology projections are the ones from First, not retuned as δ changes. Then
   |μ_{x,l}|=M^{4−25/2+o(1)},   |μ_{y,l}|=M^{4−7+o(1)}.
By the exact physical chain identity the induced normalized coefficient is κ_l=e^{iθ_l} M^-1/2 (μ_{x,l}/μ_{y,l}) k_* with k_* fixed physical extension coefficient. Under ξ≠0 the previous theorem proves k_*≠0. Therefore
   log|κ_l|=(-6+o(1))log M
and on the same canonical matched selected running trajectory g_l² log M→4pi²/3 (original running-law note and old-to-Common same spacing bridge),
   lim g_l² log|κ_l| = -8pi² .
If k_*=0 the normalized coefficient is identically zero; the displayed logarithmic limit is conditional nonzero. This is an exact log-rate, not an exact formula κ_l=c exp(-8pi²/g_l²), not an instanton prefactor, and not an equality of κ_l with the chiral scalar ξ. Its coefficient depends on the actual chosen source/target cohomology units (fixed bounded leading changes do not alter the log-rate). It is genuinely nonperturbative and invisible at every formal weak order, in contrast to any Q_n preserving N. Still no value/sign of κ_l/k_*, no proof ξ≠0, and no global physical quantum ring equivalence. Peer review pending; retain prior coarse estimate unless this arbitrary-small-loss upgrade is accepted.
