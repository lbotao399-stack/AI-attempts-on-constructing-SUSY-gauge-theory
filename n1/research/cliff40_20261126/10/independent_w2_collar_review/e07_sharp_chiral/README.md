# Sharp same-field chiral determinant ratio from native U700050 cache

Actual original field and assumptions from archived_chiral_ratios: N6 AP, source0, m=−1/5184, exact normalized-dyadic U, original center NPZ anchored to #160 1d0f4aef. Independent directed true residual cap and accretive gap give ||G_true−G_cache||_F≤ε=4.6640448e−9 for the same-site compression. No new Wilson solve or spectrum. Goal is a sharper gauge-invariant response ratio, not a physical low-mixing coefficient.

Orthogonally project the stored 12×12 cache onto Γ5-Hermitian form (A,B Hermitian, lower off-diagonal −M†), then change into the native normalized chiral basis. These projections are contractive relative to the exact block. Chiral A,B are positive by accretivity of the true inverse; both the exact cache and the segment to the true block have lower spectral floors a,b by Gershgorin and Frobenius error. For the exact rational cached blocks form K=M†A^-1 M and ratio det(B+K)/det(B). A 6×6 rational complex Gaussian elimination is performed on pinned cached entries only, and A Y=M as well as Hermitian K are checked exactly; no Wilson/retained numerical solve is performed. The resulting rational ratio has 411-digit numerator and denominator. Do not use broad individual spectral boxes to evaluate the ratio itself.

For log ratio f=log det(B+K)−log det B along this segment, directional derivatives obey
 |d_A f| ≤ ||dA||op ||M||F²/(a²b),
 |d_B f| ≤ ||dB||op ||M||F²/(ab²),
 |d_M f| ≤ 2||dM||F ||M||F/(ab).
For dA use inverse derivative and positivity of B+K; for dB use 0≤B^-1−(B+K)^-1≤B^-1 K B^-1; for dM use the two conjugate dot terms. Integrating with each perturbation ≤ε and a certified linewise upper on ||M||F gives rational δ≥|Δ log ratio|. Use [ratio_cache(1−δ),ratio_cache/(1−δ)] via e^-δ≥1−δ and e^δ≤1/(1−δ), not unverified exp rounding. Decimal presentation padded outward; all fractions checked by exact arithmetic. Final width 2.614e−9 versus previous box ~3.94e−5 (more than 15,000× smaller). This response ratio is invariant under the original adjoint same-site color conjugation.

## No transfer to J−cB
The strongest already measured same-field comparison is the midpoint Cγ0 projected raw D4×B divided by BB, with its separate directed interval, referenced in midpoint_outward_sign. D4 uses original offsite sink cuts 2/3/4, routed gauge clovers, and a different source row; it is NOT the chiral mixing determinant of G(0,0). A plain J0 time bond also has different Pin parity from B. Consequently no transfer to physical c or compound source normalization.

Exact insufficiency control: on two same-chirality Kramers pairs take full inverse response R_±=[[I_2,±I_2/4],[±I_2/4,I_2]], plus a fixed identity spectator in the opposite chirality if needed. R± commute with the same antiunitary and are uniformly Hermitian and positive, so their D=R^-1 have the same oriented positive Pf under positive reference. The source-site diagonal compressed response and the full inverse determinant 225/256 are identical; a fixed offsite spin and color projection is ±1/4. The two responses are related by unitary sign reversal at the sink, but the compared channel is held fixed. This is an algebraic insufficiency model obeying the chiral and orientation constraints, not a claim of constructing two original Wilson gauge fields. To reach the literal midpoint mixed observable one must retain its offsite source-action and transport under the original physical normalization. No fit, Pf of full lattice, new ensemble, GPU or Git.

Replay: python -B -W error check.py --native-dir PATH/untouched_upstream_53_sources --anchors PATH/shared_anchors.npz

