# Actual half-chord covariant Bianchi, Hodge energy and Wilson-force curvature-gradient receiver

Signed /root/d01_low. Deterministic actual native finite source, complement to exact force identification b6589495 and shared clover/force curvature partition a994a184. Uses the original admitted fundamental SU2 cap r_f≤1/120, adjoint δ≤1/60, true covariant shifts, no continuum force substitution. Gives an exact local curvature commutator structure and explicit global compact-patch estimate, not full physical force occurrence or sharp topological exclusion.

## 1. Actual ordered cube identity and quadratic Bianchi defect

For each i<j let k_{ij}(x)=k(U_{ij}(x))=(U_{ij}−U_{ij}†)/2 in fundamental su2; B_{ij}=ad(k_{ij}) is the true adjoint half-chord of b658. Use oriented antisymmetry and S_i as actual covariant unitary shift on Lie-valued site coordinates. The true fundamental positive link translations (call T_i here) satisfy T_i T_j=L_{ij} T_j T_i with L_{ij}=actual loop multiplication. At any distinct i,j,k compare two exact adjacent-exchange sequences reordering T_i T_j T_k into T_k T_j T_i:
  L_{ij} (S_j L_{ik}) L_{jk}
       = (S_i L_{jk}) L_{ik} (S_k L_{ij}).                          (1)
This is the actual six-face cube identity, all factors based at the common initial site through indicated true one-edge transports. It follows by commuting exactly adjacent shifts, then cancelling the same final unitary path. No arbitrary axial gauge or continuum Bianchi used. Gauge links periodic; if signed auxiliary shifts used, common AP signs cancel.

For three actual SU2 matrices U_l with fundamental chords r_l and r_l≤δ_f=1/120, expand product of I+(U_l−I). Since k is the real-linear skew projection on matrices,
   ||k(U1 U2 U3)−Σ_l k(U_l)|| ≤ Σ_{l<m} r_l r_m +r1 r2 r3
                              ≤ (1+δ_f/2)Σ_l r_l².
Applying to both sides of (1) implies for the actual covariant forward exterior curl d_S,
   ||(d_S k)_{ijk}(x)||≤(1+δ_f/2) Σ_{six true cube faces} r_f².
All transports in this sum are the actual root transports of (1). Since |ad X|=2|X| on su2 and r_adj²=4(1−r_f²/4) r_f² exactly on this true cap,
   ||(d_S B)_{ijk}(x)||≤c_B Σ_{six faces} r_adj²,
   c_B=(1+δ_f/2)/[2(1−δ_f²/4)] <.504.                             (2)
For every genuine native four-torus, each positive face belongs to four true cubes (two other directions, two sides each). Cauchy on six cube faces and this incidence give the explicit global/complete flat-exterior compact-patch bound
    ||d_S B||₂² ≤24 c_B² Σ_p r_{p,adj}⁴ ≤6.10 Σ_p r_{p,adj}⁴.      (3)
Use actual lifted/repeated occurrences if necessary. No equality d_S B=0 at nonzero curvature. In a local restricted patch retain actual face hull/boundary terms; the global compact-patch version contains all true support.

## 2. Exact discrete covariant Hodge-Weitzenbock form and cubic commutator

On increasing ordered p-form arrays with Lie entries define D_i=S_i−I, exterior creation c_i=e_i∧ and contraction a_i=c_i†. Actual forward covariant exterior d_S=Σ c_i D_i, adjoint d_S†=Σ a_i D_i†. The real scalar-product and form-slot CAR give exactly
   d_S† d_S + d_S d_S†
    = Σ_i D_i† D_i + Σ_{i≠j} c_j a_i [D_j,D_i†].                   (4)
Indeed expand a_i c_j=δ_ij−c_j a_i, diagonal commutator vanishes since S_i unitary. This is not a nilpotent covariant differential assumption. On 2-form B, for each ordered i≠j the latter matrix slot couples precisely B_{ik} to B_{jk} for the two k distinct from i,j, with its exact exterior sign. Each actual transport commutator [D_j,D_i†]=[S_j,S_i†] is a single neighboring true oriented plaquette difference in adjoint action followed by a unitary two-edge shift. Its action on the real Lie axial-vector coordinates has op coefficient exactly corresponding r_adj (upper bound sufficient). Thus each absolute scalar term is bounded by a PRODUCT of the three genuine native curvature norms: loop face in ij plane (the shifted mixed orientation), input B_{ik} on the two-edge endpoint, and output B_{jk} at starting root. No large stencil or unrelated root.

Use abc≤(a³+b³+c³)/3. There are 24 ordered distinct (i,j,k) types. Each actual physical plane appears as loop in four types, as input in four, as output in four; shifting the root preserves its sum over complete torus. Hence
    |<B, Σ_{i≠j} c_j a_i [D_j,D_i†] B>| ≤4 Σ_p r_{p,adj}³.        (5)
The constant is a genuine incidence bound, not a sharp continuum chiral cubic constant. At fixed cap it is ≤4δ T where T=Σ r_adj².

By b658's exact Wilson force F_i (left gradient of original fundamental Σ s(U_p)), the component of d_S†B is Σ_{j≠i}(S_j†−I) B_{ji}=ad(F_i), no fake smooth force, so ||d_S† B||²=4 Σ_actual positive bonds |F_i|². Combine (3)–(5):
   ||∇_S B||² := Σ_i ||D_i B||²
      ≤ 4 Σ_b |F_b|² +4 Σ_p r_{p,adj}³ +6.10 Σ_p r_{p,adj}⁴
      ≤ 4 Σ_b |F_b|² +(4δ+6.10δ²) T.                               (6)
Globally exact on actual admitted fields, or true compact patch with all boundary curvature included. This controls raw curvature derivatives through actual Wilson force and local curvature energy, not through a bound on arbitrary gauge potentials.

## 3. Shared high-pass clover curvature and a conditional small-action refinement

For a994's four ± filters on each B_{ij}, both orders agree on B exactly. Hence the sums of the two sign choices on i with negative j give
   ||A^{+-}||²+||A^{--}||²=||D_j B||²/4,
and similarly ||A^{-+}||²+||A^{--}||²=||D_i B||²/4.
Consequently its exact complementary high-pass energy R=T−||F_mid||² obeys
   R≤(1/4)||∇_S B||²
     ≤ Σ_b |F_b|² +Σ_p r³+1.525Σ_p r⁴
     ≤ Σ_b |F_b|² +(δ+1.525δ²) T.                                  (7)
Thus if an actual force energy source is small, the named raw curvature high-pass reserve is small as well, with NO independent repeat of clover norm. This is additional to exact force-average O0. At fixed δ this has a nonvanishing Oδ loss; not an automatic asymptotic weak cap.

For scalar b(x)=(Σ_{i<j}|B_{ij}(x)|²)^1/2, true covariant diamagnetic gives ||∇b||₂≤||∇_S B||₂. On a true compact patch extended by zero with its full flat exterior margin, let C_lat be any genuine dimension-four nonsharp scalar ℓ⁴ Sobolev constant from the actual native lattice. Then Σ_p r³≤||b||³_3≤√T C_lat ||∇_S B||², and Σ_p r⁴≤δ Σ_p r³. Consequently a sufficient small-energy condition
   (4+6.10δ) C_lat √T <1
yields the true coercive curvature-gradient estimate ||∇_S B||²≤4 Σ|F|²/[1−(4+6.10δ)C_lat√T].
This is only a genuinely small energy regime; the full fixed charged threshold |ν|4 is not there. In particular a microscopic scalar spike gives C_lat≥1/8, so this particular crude absorption cannot reach T≈8·(32π²/45). No sharp continuum constant assumed for arbitrary fixed-cap lattice functions. On that larger class (6),(7) are still valid explicit accounting, and actual small force or sharp chiral/cubic estimate remains independent.

Actual b658 provides only absolute per-fixed local charged force moment, not relative source-normalized occupancy or summed core force. Neither (6) nor (7) changes that. No gauge-field covariance transfer of force through arbitrary active repairs, full fixed-cap opposite spectral gap, charged pressure or score.
