# U08 actual positive quaternionic majorant for ALL chirality patterns and ALL index sectors, grouped spectral-subset Pfaffians

New strengthening of the restricted Q=0 determinant receiver15:44:18. It uses the actual K_m quaternionic skew structure, positive complete-line source and asymmetric probe on the same original positive sea. It controls the COMMUTATIVE spectral-subset coefficients of the full Pfaffian (i.e. group all permutations with the same number of pairs at each height). This is a genuine higher-degree saturation-respecting majorant, not the finer independent external-slot partition or arbitrary pairing-mask class (which may be false by15:43:03).

## 1. Exact actual skew diagonalization with native quaternionic height structure

At positive mass the true K_m satisfies K_m*=Γ K_m Γ, commutes with paired real structure, and C^-1=Γ J (original C=−J Γ, J²=−1). Consequently H=K_m Γ is Hermitian quaternionic, H²=K_m K_m*=|K_m|². Its real eigenvalues are ± |K_m| (with zero permitted); each eigenvector comes with its actual paired partner because H commutes with the antiunitary J conjugation. The whole original singular-height projector E_c commutes with H and its paired structure. Pick an orthonormal paired eigenbasis within EACH full height, purely for this algebraic integration; no measurable frame choice is necessary because every final bound is basis-independent. In this basis K_m C^-1=H J has skew two-by-two paired blocks ±s_i J where s_i=|K_m| on that height. A unit complex factor z_c at any height simply multiplies every such block by z_c.

Let F be any ordered list of 2r literal chiral original retained rows (both chiralities allowed, repeated names allowed), and write U=F |K_m|^(1/2) in this paired eigenbasis. The actual centered polynomial with one commuting formal variable per WHOLE height is
   Y(z)=p_m Pf(F (Σ_c z_c E_c K_m C^-1) F^T).
Pfaffian minor-summation (exterior expansion of the paired skew blocks) gives coefficient terms indexed by subsets I of r DISTINCT paired eigenlines: each term p_m det(U_I) times its actual unit sign and ∏_(i∈I) z_(c_i). All terms with overlapping individual slots vanish before any grouping. The physical factor p_m occurs exactly once. Therefore the absolute sum of coefficients in these commuting height variables, or any coarsening of these coefficients, is at most
   p_m Σ_(I, |I|=r) |det(U_I)| .                                (1)
Same-height degeneracies pose no issue; every intra-height permutation and all pairing terms with the same multiset of pair-heights are summed before taking the coefficient magnitude. This is NOT an arbitrary flag on individual slots.

## 2. Quaternionic paired minor convolution bound (all possible row lists)

For each fixed paired mode subset I of quaternionic dimension r, take the doubled ordered rows of U_I (one original row and one paired partner per label). Its Gram is quaternionic PSD of paired rank at most r. Apply the paired-weight determinant identity of15:44: coefficient of the product of all 2r label weights gives
  Σ_(ε∈{0,1}^{2r}) |det(U_(ε,I))|²
     = Σ_(S⊂[2r], |S|=r) D_I(S) D_I(S^c),
where D_I(S) is the positive Moore determinant of the paired row Gram restricted to I. Terms with |S|>r vanish by rank, so only equal-size complementary subsets remain. All coefficients are actual finite Gram polynomials. Thus
  |det(U_I)| <= Σ_(S,|S|=r) sqrt(D_I(S)D_I(S^c)).
Sum over I, Cauchy in that finite subset index, and use the quaternionic positive Gram minor identity
  Σ_(I,|I|=r) D_I(S)= D_Q^|K|(S).
For completeness the last identity follows by writing the quaternionic Gram of the paired rows as sum of rank-one quaternionic paired mode columns, with independent real weights on columns. Its Moore determinant is homogeneous of degree r in the weights and linear in each weight (complex determinant lemma for rank-two paired update gives square of a linear polynomial, positive root). Thus only distinct r-tuples occur; their coefficients are precisely the square paired minors' nonnegative determinants. This is the same positive finite paired Cauchy–Binet mechanism as original Square(2), not a general noncommutative determinant assumption. Setting all weights to one proves the identity. Consequently
  Σ_(I,|I|=r)|det(U_I)| <= Σ_(S,|S|=r) sqrt(D_Q^|K|(S)D_Q^|K|(S^c)).      (2)
Here D_Q^A denotes the Moore determinant of the full paired row Gram with positive Hermitian metric A. No linear independence of F or paired rows used. For each S, positive |K| commutes with chirality, so
  D_Q^|K|(S)=D_Q^|K|(S_+) D_Q^|K|(S_-).
For a same-chirality list T, exterior Hilbert-space Cauchy with the two moment weights (or the paired Gram minor positive expansion) gives
  D_Q^|K|(T) <= sqrt(D_Q^(|K|²)(T) D_Q^I(T)).
Indeed each D_Q is the square root of the complex Gram determinant, equal to the norm of the wedge of the 2|T| doubled rows after applying the metric's positive square root. Cauchy on the individual complex spectral subsets proves the displayed log-convex interpolation between metric I and |K|². Hadamard gives D_Q^I(T)<=Π_(i∈T)||f_i||².

## 3. Actual same-chirality positive source and four-factor Hölder

For every same-chirality subset T, the literal physical signed complete-line coefficient in the original positive mass source is
  P_m(T)=p_m m^|T| D_Q^(|K|²)(T)
by the exact same-chirality part m K K* and native J signs (Source(3)). This is the actual complete pair source, including possible repeated rows. Put T1=S_+, T2=S_-, T3=S^c_+, T4=S^c_-. They partition ALL 2r external rows. Combining (1),(2) and interpolation yields the pointwise positive bound
  |Y|_(subset-ℓ1)
   <= m^(-r/2) (Π_(i=1)^(2r)||f_i||^(1/2))
                 Σ_(S,|S|=r) [P_m(T1)P_m(T2)P_m(T3)P_m(T4)]^(1/4).   (3)
Empty T uses P_m(empty)=p_m. The four factors of p_m^-1/4 cancel the single original p_m in (1), and Σ |T|=2r gives exponent −r/2; no second Pfaffian probability. Use the ORIGINAL normalized undivided bare gauge/prehistory integration and Hölder with exponent4 on any actual fixed index event Q=q. Norm factors deterministic for fixed comparison rows. Then the positive source integrals on the right are all same-chirality complete lines, permitting original actual signed asymmetric probe.

Specifically at R=c*/β_N, M=aR, m=a rho, take the sign of tilt s_N=log(M/m) that suppresses the given q−q_T (q_T=+|T| on plus, −|T| on minus). Exact original mass-charge identity gives
   [1_(Q=q) P_m(T)]_m <= C_T (m/M)^|q−q_T|
for the genuine fixed retained roster (or the actual signed critical fixed-comparison marked source, once peer bound supplied), using actual positive asym probe complete-line integral and actual Z_asym/Z_m bounded. This includes empty T and every sector; choose same unchanged row at the two proof masses. The normalized bracket is undivided source divided by Z_m, not a second sea average. For T containing a genuine multistart error row, the same bound may additionally carry its actual paired-source decay at the asymmetric radius; this is the signed marked extension sought by U13.

The key exponent is
  Σ_(j=1)^4 |q−q_(Tj)| >= 2r
by pairing the plus and minus subsets, since |q−n_+|+|q+n_-|>=n_++n_- for any q. Also it is >=4|q|−2r by triangle. Therefore the product of four source bounds to the power1/4 contributes at most (m/M)^(r/2), and for |q|>r a further factor (m/M)^(|q|−r). Sum over actual index sectors q (integer subset 2Z) with bounded finite interior count and geometric outside (m/M→0). Thus (3)'s integral is at most
   C_r M^(-r/2) Π_(i=1)^(2r) R_i^(1/2)
for deterministic row norms R_i, uniformly ALL Q sectors and arbitrary physical same/opposite chirality patterns grouped together. In particular if every R_i≤C sqrt(M), the full ordinary covariance Pfaffian has uniformly bounded absolute variation in this commuting-height-subset class at any fixed degree r. Fine unit contacts can be restored by finite expansion over their deleted slots with their own physical charge and counting-norm factors as original Sharp; this is not a bound for arbitrary nonlocal unregistered equation coefficients.

For actual multistart comparison rows, each R_i<=sqrt(M) poly(t_i). Expand their finite telescopes. The largest t_i label belongs to one of the four same-chirality positive subsets in EVERY term of (3). If the genuine actual fixed signed critical probe supplies its exponential decay e^-c max(t_i) in that complete paired source (with polynomial factors for other fixed labels, all same history), then its power1/4 still makes the finite index sum uniformly convergent, with rapid-N tail as before. This extends the result to the actual retained B row rather than a single low-norm comparator. The precise multi-start critical marked source is a genuine separate supplier; do not assert it from the empty signed pressure alone.

## 4. Exact scope

This is stronger than the earlier Q=0 opposite determinant: it handles all same/opposite blocks jointly with native paired spectral saturation, every index sector, the actual residual mass and positive signed probe, and full grouped Pfaffian coefficient without multiplying independent inverse moments. It gives a potential rigorous equivalent for physically required GROUPED height filters if the actual application uses that class.

It still **cannot** justify finer independent EXTERNAL SLOT height assignments (or pairing-dependent flags when their permutations should cancel). Repeated equal rows split into distinct heights can have nonzero independent-slot value although the unprojected exterior is zero, as U13 pointed out; the commutative polynomial here deliberately sums those permutations. The stronger arbitrary repeated matching-mask assertion can even conflict with true rare-index nonzero chiral source (15:43). The theorem must be crosswalked against the literal required U08/U09 source tests and actual physical application; no conflation or automatic score. The higher fixed-source critical-radius bound on adapted multistart labels and native formal suppliers remain open/for peer. No new physical mass fit or distinct gauge law.