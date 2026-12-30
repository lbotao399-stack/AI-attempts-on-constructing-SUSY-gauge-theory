# Literal centered Step06 gauge block: uniform quadratic fluctuation gap

Exact source: author's `Paper.Transport.crossing`, `blockGauge`, `GaugeEnergy.bend`, `GaugeCurl.curl`, `GaugeAlgebra.bending_bound`. Native `transport_bend_derivative` and `crossing_sum_derivative_generators` already pass exact Lean4.32 in [packet100], and the polar derivative formula was independently checked. Here is an actual centered-tree coercivity proof, rather than an equality to the older corner-rooted form.

## 1. Local path-replacement lemma

For an oriented path p let V_p be transport and L_p the right-trivialized derivative along the literal bend. Native path recursion gives L_(pq)=L_p+Ad_(V_p)L_q and L_(p^-1)=−Ad_(V_p^-1)L_p (the reversed derivative follows from V_p V_p^-1=I). Fix a finite bound on path lengths and lifting coordinates. Suppose two paths a,b with the same lifted endpoints differ by one elementary square swap or insertion/deletion of a reversed edge. For square swap, P=V_a V_b^-1 is a conjugate of the elementary plaquette or its inverse, hence ||P-I||≤ε. Write

    L_a − L_b = L_(a b^-1) + (Ad_P−1)L_b.

The first term is the oriented plaquette generator. At the author's positive first corner it is exactly literal `curl U X`. Reversing a loop at the same base gives minus unitary transport and preserves the norm. For a cyclicly shifted plaquette P'=b a if P=a b, `Ad_(V_a)L_(P')=L_P+(Ad_P−1)L_a`, so cyclic shifts change the norm bound by at most 2ε||L_a||, another local edge cost. The same computation handles a base path conjugation. The second term is bounded by 2ε ||L_b|| ≤ 2ε sum_{e in b} ||X_e||, using unitary transports. Insertion/deletion of a reversal gives zero exactly. For shared prefix u and suffix v, the path recursion gives

    L_(u a v)−L_(u b v)
      = Ad_(V_u)[L_a−L_b + (Ad_(V_a)−Ad_(V_b))L_v],

and the extra suffix term is ≤2ε sum_{e in v}||X_e||. Thus for any fixed finite chain of such moves the difference is bounded by C times the sum of nearby literal curl norms plus Cε times the sum of neighboring edge norms. This is valid in a torus by projecting the finite lattice paths and their plaquette swaps from the universal integer lattice; repeated edges are counted with finite multiplicity, not omitted. All constants depend only on a fixed length bound (here b=3).

Every path of bounded length with fixed lifted endpoints can be reduced to the same monotone coordinate-order path by finitely many adjacent swaps and canceling reversals. Hence this estimate applies uniformly to the particular actual centered block paths below, without assuming nontrivial global toron holonomy is I.

## 2. Recover each fine edge from the actual centered tree and coarse derivative

Partition fine gauge sites into the literal cells C_y=3y+{-1,0,1}⁴ (coordinate arithmetic with chosen lifts). For a site x let c(x) be the center, and let p_x be the exact `toCell 1 d` path from c(x) to x. Its oriented edges are a finite spanning tree, because each path is in coordinate order, and the parent of any noncenter vertex is obtained by reversing its last nonzero-coordinate step. Denote the union of these physical tree edges by T_ctr. For a forward edge e=(x,i) construct the actual path P_e=p_x e p_(x+i)^-1 from c(x) to c(x+i). The path derivative identity gives

    ||X_e|| ≤ ||L_(P_e)|| + sum_{g in p_x ∪ p_(x+i)} ||X_g||.

No approximation is used here; transport of X_e is unitary and the two tails are actual tree links. If c(x)=c(x+i), P_e is contractible with same lifted endpoints; the local replacement bound gives ||L_(P_e)|| ≤ local curl sum + ε local edge sum. If the centers differ, they are adjacent along i and the lifted displacement is 3e_i. Let R_(y,i)=straight_i³ from 3y. By the same path replacement bound, ||L_(P_e)−L_R|| is controlled by local curls plus ε local edge sum.

The literal crossing paths C_d in `Transport.crossing` also have the same lifted endpoints as R. Their (transported) generator average (1/81)Σ L_(C_d) differs from L_R by the same finite local bound. Small curvature gives all V_(C_d)V_R†=I+O(ε); the literal quaternionic polar derivative derived earlier gives

    ||Xbar_(y,i) − (1/81)Σ_d L_(C_d)|| ≤ C ε Σ_local edges ||X_e||,

where Xbar=-i D(blockGauge) blockGauge†, not an assumed corner `gaugeAverage`. In particular ||L_R|| ≤ ||Xbar_(y,i)|| + C local curls + Cε local edge sum. Combining both cases, for every fine edge e,

    ||X_e|| ≤ C[local tree sum + local curl sum + local coarse Xbar sum
                         + ε local edge sum].

All terms lie within a fixed finite neighborhood of the cell pair and have uniformly bounded incidence when summed over e. Cauchy–Schwarz on each finite sum and summation over the entire torus therefore yield

    Σ_e ||X_e||² ≤ C₃[Σ_(e∈T_ctr)||X_e||² + Σ_p||curl U X||²
                         + Σ_(y,i)||Xbar_(y,i)||² + ε² Σ_e||X_e||²].

Choose ε small enough to absorb the last term. This proves the literal centered-cell Poincare/coercivity estimate, retaining exact tree gauge and actual coarse derivative. Finite-volume constants uniform in N, and no occurrence of the older corner tree/average is assumed.

## 3. Actual quadratic gauge gap

For X_e=pauliSum(A_e), the operator matrix norm squared equals sum of three real coordinates squared (Pauli anticommutator; existing author's `Generator.norm_sq`). The existing `bending_bound` for each plaquette gives Wilson Hessian ≥ sum of squared covariant curls minus Cε Σ_e||X_e||², with fixed local incidence. Add the actual centered tree penalty and actual derivative of the Step06 quaternionic polar block constraint:

    E_ctr(U,A)=S_W''(U;A)+Σ_(e∈T_ctr)||X_e||²+Σ_(y,i)||Xbar_(y,i)||².

The centered finite-cell estimate above and an additional smaller choice of ε yield E_ctr≥c Σ_e||X_e||², c>0 independent of volume/background. This is the quadratic part of the actual block constraint, not a new proof for the nonlinear measure.

Both actual Step06 fluctuation forms therefore have candidate mathematical uniform coercivity: gauge by the above centered paths, gluino by the separately peer-reviewed odd three-site unsigned-block Poincare at arbitrary AP seam. Actual `Paper.step07` already supplies the analogous strict formal corner forms and general gap→decay/determinant machinery. For the literal forms, finite support and smooth gauge dependence on the small-curvature branch supply local kernel bounds; decay/control follows by the same finite-range inverse construction once the exact native centered path replacement and polar derivative are formalized. The interacting regulated effective action, Gaussian/Pfaffian integral and higher-order cluster expansion still require actual proof.

Independent source peer ACCEPT at 16:12, with this explicit convention: compare **lifted centers** c(x), c(x+i), not just their residues on the torus. Even if the coarse torus has one cell in a direction, a fine link crossing the cell boundary has lifted center displacement 3e_i, so it is treated as a coarse crossing, not a contractible zero-displacement loop. The finite path swaps, cyclic correction, centered tree parent, and uniform incidence argument remain valid with repeated projected edges counted. This resolves the small-period geometry without a toron=identity assumption.
