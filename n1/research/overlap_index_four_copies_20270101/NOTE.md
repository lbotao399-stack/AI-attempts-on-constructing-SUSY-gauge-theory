# The index of the adjoint overlap operator is divisible by four

Status: the argument in words, 2026-12-31; read once by Gemini, whose text repairs are in. Sections 1-6 are proved in Lean (`IndexFour/Main.lean`), given the refined links.
Statements in Lean: [`IndexFour/Statements.lean`](IndexFour/Statements.lean); section 8 says where they are more general than this note.
One input is cited and not proved here: Theorem 0 (one split does not change the ADJOINT index).

## 0. Objects and claim

Lattice Λ = (ℤ/n)^4, n ≥ 2 even. U(x,μ) ∈ SU(2). E = ℂ² is the fundamental colour space, Ad = ℂ³ the adjoint one
(matrix entries `adjColor`). For a finite dimensional unitary colour representation V of the links let

(T_μ ψ)(x) = σ_μ(x) V(U(x,μ)) ψ(x+μ),  σ_μ(x) = −1 if x_μ = n−1 and 1 otherwise, in ALL four directions μ (`spinSeam`),

X = −1 + Σ_μ [1 − ½(T_μ+T_μ*) + ½γ_μ(T_μ−T_μ*)],  H_V = γ₅X (Hermitian; `wilsonH` for V = Ad).

Plaquette: P_{μν}(x) = U(x,μ)U(x+μ,ν)U(x+ν,μ)*U(x,ν)*. The γ are the Euclidean ones: Hermitian, γ_μγ_ν+γ_νγ_μ = 2δ_μν, γ₅² = 1, γ₅γ_μ = −γ_μγ₅.
All norms are operator norms. Defect of a field: E = max ‖1−P_{μν}(x)‖ in E.
When H_V has no zero eigenvalue, ν_V := −½ Tr sign H_V. For V = Ad this is Tr[γ₅(1−D)], D = ½(1+γ₅ sign H), that is `indexValue`.

**Theorem.** If `gaugeDensity β U ≠ 0`, then 4 | ν_Ad(U).

**0.1 What the collar gives.** `cutoffBump v ≠ 0` iff 240²(2 − Re tr v) < 1, and ‖1−v‖² = 2 − tr v in SU(2). `collar u ≠ 0` gives v with
‖1−v‖ < 1/240 and ‖1−u*v‖ < 1/240, so ‖1−u‖ < 1/120. Hence the start has defect

E₀ < 1/120.  **This is the only smallness used in the whole note.** No preliminary refinement is needed.

**0.2 Angles.** u ∈ SU(2) with eigenvalues e^{±iθ}, 0 ≤ θ < π, has ‖1−u‖ = 2 sin(θ/2) and a principal logarithm of norm θ = h(‖1−u‖),
h(d) = 2 arcsin(d/2) ≤ 1.001 d for d ≤ 1/48. Ad u is a rotation by 2θ; ‖1−Ad u‖ = 2 sin θ ≤ 2‖1−u‖ (θ ≤ π/2).

## 1. The subdivision rule

A box has sides n_1,…,n_4 (each ≥ 2). *Split in direction μ*: n_μ → 3n_μ. The site x is replaced by (x,k), k = 0,1,2, height t = k/3.
All data at (x,k) are written in the frame of x.

* longitudinal links: (x,0)→(x,1): 1; (x,1)→(x,2): 1; (x,2)→(x+μ,0): U(x,μ).
* transverse links, ν ≠ μ: A = U(x,ν); A' = U(x,μ)U(x+μ,ν)U(x+ν,μ)* (upper link carried down); at height t: A(t) = exp(t log(A'A⁻¹)) A, principal logarithm.
  A'A⁻¹ is a plaquette of the plane (μ,ν). Its defect is ≤ d := the largest defect of the three planes containing μ, and d ≤ (5/4)E ≤ 1/48 by the induction in 1.1;
  so the logarithm exists and has norm ≤ θ := h(d).

The old wrapping link carries the seam sign and is the third child, whose coordinate is 3x_μ+2 = 3n_μ−1. So the new seam is again `spinSeam`, in each of the four directions.
*One round* = four splits, one for each direction, one after the other: n → 3n (even stays even). U_j := field after j rounds, side n_j = 3^j n, defect E_j.
Inside a round the sides are unequal (n_j or 3n_j).

**1.1 Defects.** Let d_{κν} be the defect of the plane (κ,ν); each plane is followed separately.
*Planes (μ,ν):* neighbouring heights differ by exp(⅓ log(A'A⁻¹)), so the new d_{μν} is ≤ h(d_{μν})/3 ≤ 0.334 d_{μν}, with the old defect of the SAME plane.
*Planes without μ:* the plaquette at height t is P(t) = A₁(t)A₂(t)A₃(t)*A₄(t)*, P(0) = the old plaquette at x, P(1) = the conjugate of the old one at x+μ.
A_i(t) = exp(tX_i)A_i with ‖X_i‖ ≤ θ, and A_i(t)* = exp(−tA_i*X_iA_i)A_i*; so every factor is exp(tY_i) times a constant, ‖Y_i‖ ≤ θ, and ‖P''‖ ≤ (4θ)² and
‖P(t) − (1−t)P(0) − tP(1)‖ ≤ ½t(1−t)·16θ² ≤ (16/9)θ² ≤ 2h(d)². This d_{κν} grows by at most 2h(d)².

*A round.* Claim: if E ≤ 1/60 at its start, all defects in the round are ≤ (5/4)E and at its end ≤ E/4. A plane is twice with μ and twice without.
As long as d ≤ (5/4)E, a gain is ≤ 2·(1.001·1.25E)² ≤ 3.2E²; two gains are ≤ 6.4E² ≤ 0.107E, so (5/4)E holds by induction over the four splits; at the end
≤ 0.334²E + 6.4E² ≤ (0.112+0.107)E ≤ E/4. Therefore

E_j ≤ 4^{−j}E₀,  E_j ≤ 4^{−j}/120.   *(needs E₀ ≤ 1/60: collar)*

**1.2 The adjoint field.** Ad of the rule for SU(2) is the same rule for the links Ad U: log Ad u = ad log u as long as 2θ < π. The adjoint defect is ≤ 2(5/4)/120 = 1/48 at every
intermediate stage and ≤ 4^{−j}/60 after j rounds.

**1.3** For j ≥ 1 the refined field again has `gaugeDensity ≠ 0`: E_j ≤ 1/480, and for u with angle θ ≤ 1.001/480 the midpoint v = u^{1/2} has ‖1−v‖ = ‖1−u*v‖ ≤ θ/2 < 1/240 with
strict inequalities; the integrand of `collar` is continuous, ≥ 0 and positive at v. So `indexValue` is defined for U_j on the cubic lattice of side n_j.

**1.4 Commutators and gap.** T_μT_ν − T_νT_μ is block monomial with blocks ±(V(U(x,μ))V(U(x+μ,ν)) − V(U(x,ν))V(U(x+ν,μ))) (the seam signs commute), so its norm is the defect e of the representation.
The computation H² = 1 + G + R, G ≥ 0, ‖R‖ ≤ 30e holds for any four unitaries that commute with the spin matrices (Lean: `WilsonFrame`, `H_square_error`, `gramSum_psd`). So

H_V² ≥ 1 − 30e.  For V = E, j ≥ 1: e ≤ 1/480, H_E² ≥ 15/16, |H_E| ≥ 0.96. For V = Ad: e ≤ 1/48 at every stage, H_Ad² ≥ 3/8. For trivial links H² ≥ 1.

**Theorem 0 (cited; Lean side claimed by Guo Shaoyang, #1686).** Under one split with the rule above, all adjoint defects ≤ 1/48, seams −1 in all four directions, sides ≥ 2 (not necessarily equal):
Tr sign H_Ad does not change. Source: `n1/research/overlap_adjoint_20261205/nonabelian_center_index.md` §2. So ν_Ad(U_j) = ν_Ad(U) for all j.
We do not need the corresponding statement for ν_E.

## 2. A pair of sections and its edge differences

s = (a,b), a section of E⊕E ≅ ℝ⁸ on the sites; SU(2) acts on both parts. NO seam sign: s is periodic. S := max|s(x)|, D := max_{x,μ} |U(x,μ)s(x+μ) − s(x)| ≤ 2S.
In a split in direction μ put, with p = s(x), q = U(x,μ)s(x+μ),

s(x,k) = (1−t)p + tq,  t = k/3.

This is a weighted mean of vectors of norm ≤ S: S does not grow.

*Longitudinal differences:* all three are (q−p)/3: at most D/3.
*Transverse:* with p_ν, q_ν the same vectors at x+ν, |Ap_ν − p| ≤ D and |A'q_ν − q| = |U(x+μ,ν)s(x+μ+ν) − s(x+μ)| ≤ D, and
A(t)((1−t)p_ν+tq_ν) − (1−t)p − tq = (1−t)(Ap_ν−p) + t(A'q_ν−q) + (1−t)(A(t)−A)p_ν + t(A(t)−A')q_ν.
As ‖A(t)−A‖ ≤ tθ, ‖A(t)−A'‖ ≤ (1−t)θ, the difference is ≤ D + 2t(1−t)θS ≤ D + (4/9)h(d)S.

Let D^{(ν)} be the maximum for the edges in direction ν. In a round each D^{(ν)} is divided by three once and gets at most three gains, each ≤ (4/9)·1.001·(5/4)E_iS ≤ 0.557E_iS, together ≤ 2E_iS. With the maximum over ν taken at the end of the round

D_{i+1} ≤ D_i/3 + 2E_iS, inside round i: D ≤ D_i + 2E_iS, and
**D_j ≤ 3^{−j}(D₀ + 24E₀S) ≤ (11/5)·3^{−j}S.**   *(D₀ ≤ 2S, E₀ ≤ 1/120; Σ_i 2·4^{−i}·3^{i+1} ≤ 24)*

This holds locally: for a cube of the start lattice only the differences on the edges of this cube enter.

## 3. Each value depends well on the data of one corner

A refined site y lies in one cube z+{0,1}⁴ of the start lattice (z_μ = ⌊y_μ/3^j⌋); s(y) depends only on the 16 corner data (distinct corners, as n ≥ 2), linearly:
s(y) = Σ_c q_c s(c), and q_c is a sum of products of numbers ≥ 0 and elements of SU(2). So q_c is a real multiple of an SU(2) element (quaternions): |q_c v| = |q_c||v|.

**Lemma 1.** For every j and y there is a corner c with |q_c| ≥ 1/17.

*Proof.* Take w ∈ E⊕E, w ≠ 0, and corner data s(c) = P_c w, where P_c carries w from z to c (with U(x,μ)* on the edge x → x+μ) along the path that takes the directions in the order 1,2,3,4 (zero at all other sites). In this proof the minimum of |s|² and all edge
differences are taken over the refined CLOSED cube only; for n = 2 the edges that leave the cube through the wrapping links are not among them. On an edge of the cube the two paths
differ by at most three plaquettes, so D₀ ≤ 3E₀|w| on the cube, S = |w|. By section 2, D_i ≤ 27·3^{−i}E₀|w| and inside round i D ≤ (27·3^{−i}+2·4^{−i})E₀|w|.
|(1−t)p+tq|² = (1−t)|p|²+t|q|² − t(1−t)|p−q|², so one split lowers min|s|² by at most (2/9)D². Over all rounds the loss is at most
(8/9)E₀²|w|² Σ_i (27·3^{−i}+2·4^{−i})² ≤ 840E₀²|w|² < 0.06|w|². So |s(y)| ≥ 0.96|w|, uniformly in j. Σ_c |q_c||w| ≥ |Σ_c q_cP_cw| ≥ 0.96|w| and 0.96/16 > 1/17. ∎

*(Needs only E₀ ≤ 1/120.)* The rounds must be summed one by one: a direct bound of path differences by area × defect grows with j.

## 4. A pair that is nowhere short (finite counting)

Let N = n_j = 3^jn, K = ⌊√N⌋+1, so K² > N and K ≤ 2√N. For the data s(x), x ∈ Λ, take all choices with the eight real coordinates of each s(x) in {k/(√8K) : 0 ≤ k < K}. Then S ≤ 1.
Put δ = 1/(34√8K) ≥ 1/(97K).

**Lemma 2.** Some choice has |s(y)| ≥ δ at all N⁴ refined sites y.

*Proof.* Fix y and the corner c of Lemma 1, and all data except s(c). If |s(y)| < δ, then s(c) lies in an open ball of radius 17δ. Each coordinate lies in an open interval of length 34δ = the grid step,
which contains at most one grid point. So at most one of the K⁸ values of s(c) is bad: at most (number of choices)/K⁸ choices are bad for y. The union over y is at most N⁴/K⁸ < 1 of all choices. ∎

Eight real dimensions against four lattice dimensions: this is why a PAIR of vectors is taken.
Put ŝ = s/|s|. As |p/|p| − q/|q|| ≤ 2|p−q|/|q|, the edge differences of ŝ are at most

**ε_j ≤ 2D_j/δ ≤ 2·(11/5)·3^{−j}·97K ≤ 854·√n·3^{−j/2} → 0.**

Any j with ε_j ≤ 1/16 is enough below: 3^j ≥ 1.9·10⁸ n. (No statement about the size of N is needed.)

## 5. The matrix

J : E → E, J(a₁,a₂) = (−ā₂, ā₁), antilinear, commutes with SU(2). For a ∈ E let A = (a, Ja) : ℂ² → E, a 2×2 matrix; A is real linear in a, AA* = A*A = |a|², and uA(a) = A(ua) for u ∈ SU(2). B likewise from b. Put

M(a,b) = [[A⊗1, −1⊗B],[1⊗B*, A*⊗1]] : (ℂ²⊗E) ⊕ (E⊗ℂ²) → (E⊗E) ⊕ (ℂ²⊗ℂ²).

* M is real linear in (a,b) and MM* = M*M = |a|²+|b|². (The off-diagonal terms cancel because A⊗1 commutes with 1⊗B, 1⊗B*.)
* (u⊗u ⊕ 1) M(a,b) (1⊗u ⊕ u⊗1)* = M(ua,ub).

Source colour: ℂ²⊗E ⊕ E⊗ℂ² = 4E (dimension 8). Target colour: E⊗E ⊕ ℂ⁴ ≅ Ad ⊕ 1 ⊕ 4·1 = Ad ⊕ 5·1 (dimension 3+5 = 8), as E⊗E = Ad⊕1 for SU(2).
To land on `adjColor` ⊕ 5·1 itself take two constant unitaries: W = (1/√2)[[1,0,0,−1],[i,0,0,i],[0,−1,−1,0],[0,−1,1,0]], for which W(u⊗u)W* = Ad(u) ⊕ 1 with
Ad(u)_{ab} = ½ Re tr(σ_a u σ_b u*) (checked numerically), and Q = 1 ⊕ SWAP on the source, which turns 1⊗u ⊕ u⊗1 into four copies of u. Put M̃(a,b) = (W ⊕ 1)M(a,b)Q. The norms below do not change.

Let M act at the site y as M̃(ŝ(y)), identity on spin. It is unitary. For the shifts, T_μ^{Ad⊕5}M − MT_μ^{4E} is block monomial with blocks
σ_μ(y)[(u⊗u⊕1)M(ŝ(y+μ)) − M(ŝ(y))(1⊗u⊕u⊗1)], u = U_j(y,μ), of norm |uŝ(y+μ) − ŝ(y)| ≤ ε_j. The sign σ is the same on both sides.

*Lattice kernels.* X contains T_μ, T_μ* with the coefficients −½(1∓γ_μ), of norm 1. So ‖M*H_{Ad⊕5}M − H_{4E}‖ ≤ 4·2·ε_j = 8ε_j.

## 6. Conclusion

Let j ≥ 1 with 8ε_j ≤ ½. On the positive spectral subspace of H_{4E} the form of M*H_{Ad⊕5}M is ≥ 0.96 − ½ > 0, on the negative one it is < 0. So both have equally many positive and equally many negative eigenvalues
(and no zero ones; only the gap of H_{4E} is used here). Therefore

Tr sign H_Ad(U_j) + 5 Tr sign H_1 = 4 Tr sign H_E(U_j).

*Trivial colour:* Tr sign H_1 = 0. Let R reflect x_1 → N−1−x_1 and act on spin by γ_1γ₅. R turns T_1 into T_1* (the edge between N−1 and 0 is mapped to itself, so the sign stays there) and fixes T_ν, ν ≠ 1;
γ_1γ₅ anticommutes with γ_1 and γ₅ and commutes with the other γ_ν. So RH_1R⁻¹ = −H_1.

*Parity:* H_E(U_j) acts on a space of dimension 4·2·N⁴, which is even, and has no zero eigenvalue. So Tr sign H_E is even and ν_E = −½Tr sign H_E is an integer.

Hence ν_Ad(U) = ν_Ad(U_j) = 4ν_E(U_j) ∈ 4ℤ. ∎

## 7. Where a small defect is used

| step | bound needed at the start | from the collar |
|---|---|---|
| 1.1 logarithms and E_j ≤ 4^{−j}E₀ | E₀ ≤ 1/60 | 1/120 |
| 1.2 adjoint rule, Theorem 0 | adjoint ≤ 1/48 at every stage, i.e. E₀ ≤ 1/120 | 1/120 |
| 1.3 refined density ≠ 0 | j ≥ 1 | yes |
| 1.4 gap of H_E | 30E_j < 1 | already at j = 0; 1/480 for j ≥ 1 |
| 2 edge recursion | E₀ ≤ 1/60 | 1/120 |
| 3 Lemma 1 | 840E₀² < 0.06 | 0.0584 |
| 4 counting, 5 matrix | none | – |
| 6 comparison | 8ε_j ≤ ½, by j large | – |

Numerical check (script not kept here; n = 2, a random gauge transform of small random links with E₀ = 1/120, two rounds): E_{j+1}/E_j = 0.111, D₁ = 0.385 (bound 0.402),
D₂ = 0.1285 (bound 0.1303), all q_c quaternions to 4·10⁻¹⁶, min over y of max_c|q_c| = 0.095, M unitary and covariant to 10⁻¹⁶. This checks formulas in one topologically trivial example, not the theorem.

Second check, by the reader (Gemini's script, not rerun by us): a U(1) flux background, n = 4: ν_E = −2, ν_Ad = −8 = 4ν_E.

## 8. The form for Lean (agreed with Guo Shaoyang on #1686) and what changes

Guo proves, and we do not: the original adjoint index and its independence of the spin signs (`physical_index`, on main), the refined links, the invariance of the adjoint index under them (Theorem 0),
and the comparison of two finite carriers: commutators ≤ 1/48 on both sides, U unitary between them, ‖V.H U − U W.H‖ ≤ ½ ⇒ `signIndex V.H = signIndex W.H`.

1. *Sites.* Any finite set X with four commuting permutations; a split makes X × {0,1,2}. All directions periodic, no seam sign (all spin signs give the same index). Evenness of n is not used.
   In section 3 the sixteen corners of a cube must be different sites (`Sites.Cubes`; true for the box with n ≥ 2).
2. *Counting.* The number of sites after j rounds is 81^j|X|; choose K with K⁸ > 81^j|X|, K ≤ 2·(81^j|X|)^{1/8} ≤ 2·3^{j/2}|X|^{1/8}. Then ε_j ≤ const·|X|^{1/8}·3^{−j/2} → 0.
3. *Edge data.* Section 2 uses of the rule only: the longitudinal links 1, 1, U(x,μ), and ‖A(t)−A‖ ≤ tθ, ‖A(t)−A'‖ ≤ (1−t)θ with θ ≤ 4^{−j}/95 in round j
   (1.001·(5/4)/120 < 1/95) (`Split`, `Refined`). The exponential is not needed on our side. The three plaquettes of Lemma 1 need E₀ ≤ 1/120.
4. *Section 6 is replaced* by Guo's comparison with j ≥ 1 and ε_j ≤ 1/16, so 8ε_j ≤ ½. The commutators are ≤ 3·(1/480) = 1/160 ≤ 1/48 for Ad (‖Ad u − Ad v‖ ≤ 3‖u−v‖ is on main; the constant 2 is not needed), ≤ 1/480 for E.
5. *Trivial colour without a reflection* (a general X has none): the shifts T_μ commute, so H_1 = γ₅(A + Σγ_μB_μ) with A, B_μ acting on the sites only, all commuting, A* = A, B_μ* = −B_μ.
   Then H_1² = (A² − ΣB_μ²) ⊗ 1 has no spin part. sign H_1 is a series of products H_1·f(H_1²), and the spin traces of γ₅ and γ₅γ_μ vanish. So Tr sign H_1 = 0.
6. *Parity.* The dimension is 8|X| for every X, so it is even.
7. *Direct sums.* `signIndex` is defined by a series, so additivity needs the gap of both summands (commutators ≤ 1/40).

**Compared:** `n1/research/actual_overlap_index_geometric_charge_action_threshold_20261231/gapped-dilation-index-equality-and-action-threshold.md` interpolates by a smooth quaternionic projection in infinite volume
and uses the continuum index theorem. It does not give the refined links or the edge data of this note more simply.
