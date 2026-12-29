# Actual original p path row vs same-p minimizing-frame row: quadratic mean-frame defect plus directional variance

Continuation of packet72. This resolves one part of actual p-path/h-frame mismatch at a single step, with exact SO3 adjoint mean rather than absolute individual path mismatch. Still not p-vs-w weight mismatch in predictor bond and not full physical K_B. No score.

For each actual row root y, original p=four-box digits/orders, and predictor rooted h_y,x. After removing the same common endpoint root frame Φ_y, let P_{y,x,π} be actual lifted coordinate path transport to the root; all SU2 unitary in fundamental lift, adjoint action on spin-color. Set
  q_i = P_{y,x,π} h_{y,x}^{-1},   a_i=Ad(h_{y,x}) v_x
(with actual AP seam sign included in a_i according to lifted endpoint; transports compared in same physical lift). Scalar probability p_i. Original row S_p^P v = L² Φ_y Σ p_i Ad(q_i)a_i; same-p h observer S_p^h v=L² Φ_y Σ p_i a_i. Let m=Σ p_i q_i, Q_p=m/|m|, ρ=1−|m|², A=Σ p_i a_i, V=Σ p_i ||a_i−A||². On true weak minimizing frame paths all q_i near a common quaternion, so ρ≤C_L t²; Q_p defined. This Q_p is an actual common root unitary determined by actual earlier gauge, not a new row-dependent field; it may be included as bounded common row frame change if coarse gauge also transformed accordingly.

## 1. Exact mean adjoint second-order deviation

Set r_i=Q_p^-1 q_i so E r_i=s I real positive s=|m|. Write r_i=t_i+z_i (real scalar+imaginary quaternion), E z_i=0, E t_i=s. For imaginary color v,
   Ad(r_i)v−v = 2 t_i z_i×v + 2 z_i×(z_i×v)
(up to fixed conventional sign of cross product, norm unaffected). Since mean z_i=0, first mean term =2 E (t_i−1) z_i×v. |z_i|≤1, t_i≤1, E(1−t_i)=1−s. Second mean norm≤2 E |z_i|² ||v|| ≤4(1−s)||v|| because |z|²=(1−t)(1+t)≤2(1−t). Thus
   ||E Ad(q_i)−Ad(Q_p)|| ≤6(1−s)≤6ρ.
No assumption t_i near1 needed except m≠0; exact mean cancels first order even if individual q_i vary. Also ||Ad(q_i)−Ad(Q_p)||≤2|q_i−Q_p| (quaternion product telescope), E|q_i−Q_p|²=2(1−s)≤2ρ. Therefore
 ||Σ p_i Ad(q_i)a_i − Ad(Q_p)A||
 ≤ [E||Ad(q_i)−Ad(Q_p)||²]^(1/2)√V +||E Ad(q_i)−Ad(Q_p)||·||A||
 ≤C √ρ √V +Cρ ||A||.                                  (3)
This holds arbitrary adjoint spin-color direct sum (real/imag/spin) with same norm. No local amplitude ratio or phase chart.

## 2. Physical p-path row comparison to same-p h observer

Rotate same-p h row output by Φ_y Ad(Q_p)Φ_y^{-1}, exact unitary U_y^row on each output. On all weak stencils with ρ≤ρ_*,
  ||(S_p^P−Urow S_p^h)v||²
       ≤ C ρ_* [||v||²−||S_p^h v||²]+C ρ_*² ||S_p^h v||²,       (4)
because actual p row occupancy gives L⁴ΣV exact h-row defect, no state-dependent count. On bad rows use raw unitary/Jensen with actual stencil low mass (earlier typed rare mark). For row Gram, both contractions, expansion difference D=SP−U Sh has
  | ||SP v||²−||Sh v||² | ≤2||Sh v||·||D v||+||D v||²
and hence ≤C√(ρ_* defect_h)·||v|| +C ρ_*||v||². If want combine with defect_h use 2ab≤ε defect +Cε^-1ρ ||v||²; thus original path row loss bounded by constant matched h row loss plus Cρ||v||². This is quadratic in weak curve scale, not linear root-frame mismatch Ct. It does NOT assert near-isometry expectation unless actual source pays ρ weighted through all steps or matched defect lower.

## 3. Remaining physical predictor weight mismatch and root rotation

Original predictor samples weighted w=J boxes, h endpoint frames. Packet72 exact directional gradient transfer for S^w_h. Equation(4) bridges original P paths to same-p h rows modulo actual common Q_p output gauge. Also w≥c_L p gives ||S_p^h−S_w^h||²≤C_L defect_w (exact old comparison), but this may be large. Need true p-vs-w weight derivative/variance on physical low frame, and transporting the Q_p frame change CONSISTENTLY to actual coarse predictor/link for next step (since it varies by row y). A pure comparison root rotation without rotating next physical gauge row is not allowed. Gauge covariance permits simultaneously rotate coarse relative gauge Q by Q_p endpoints; then directional mean lemma for same h frame may need incorporate those Q_p rotations as true new connector samples. The frame difference itself becomes relative coherent field; packet67 exact tangent handles this by gradient C_j, nonlinear all-frame tracking still open.

This resolves actual path-frame mismatch at one step with explicit quadratic + variance error, no assumption uniform amplitude or rank-two phase. It does not bound original full K_B absolute, which packets65/66 show impossible deterministically on all weak curvature/raw histories. No occurrence, no gate/score.
