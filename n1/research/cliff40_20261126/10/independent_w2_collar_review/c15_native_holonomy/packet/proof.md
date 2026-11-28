# Native arbitrary-L AP perturbation: local norm receipt and flat holonomy obstruction

Fix an admissible side geometry n_f=L n_c with even n_c, actual odd L, original antiperiodic fermion seam, native fixed W5 mass/coefficient and coarse mark. The flat mass-window theorem from the anchored flat analysis at 8892f0549688924b6bc16210e562e9acd9f0b9db gives (||D_0^{-1}||/L≤c) and (sigma_{min}(C_0)≥s>0) at fixed n_c for all sufficiently large L, where here subscript 0 denotes the **same mass in the flat background** and (C_0=(I+Q_0D_0^{-1}Q_0^*)/L). Its dependence on fixed n_c is essential. The purpose is stability of the original interacting gauge background lift, not a claimed source/continuum closure theorem.

## Proposition: a scale-weighted local defect suffices without volume averaging

Let (D=D_0+E) be original Wilson plus native gauge couplings, (M=D+Q^*Q), (S=L[I−QM^{-1}Q^*]), and (eta=||Q−Q_0||). All quantities must be in one compatible rooted gauge/spin convention with the same AP seam. Native path-averaged (Q) has (||Q||≤1) on every configuration: each site matrix has norm ≤L^-2, a cell has L^4 members, and different cell rows have disjoint support, so Cauchy gives norm ≤1. Let (a=L||E||). If
```
ca<1,
b=c² a/(1−ca)+2c η < s,
```
then D, M, and S are invertible, with exact (C=S^{-1}=(I+QD^{-1}Q^*)/L), (||C−C_0||≤b), and (sigma_{min}(C)≥s−b). Also (||M^{-1}||/L≤ c/(1−ca) + [c/(1−ca)]²/(s−b)). To prove: Neumann at D0 gives (L^{-1}||D^{-1}−D_0^{-1}||≤c²a/(1−ca)). Expand only the two marked Q legs at reference D0 and use norms ≤1 for the (2cη) term. Once C is invertible, Woodbury guarantees M invertible and gives the stated estimate; no circular assumption on M. The real oriented Pfaffian stays positive on any native path from the positive flat anchor that maintains these inequalities (also need the original real skew charge convention along the path). A bound at a single disconnected target does NOT choose a Pf sign independently.

One useful general certificate is the block Schur test: if local coefficient blocks E_xy in spin×color obey
```
r_L=sup_x Σ_y exp(μ d(x,y))||E_xy||,
c_L=sup_y Σ_x exp(μ d(x,y))||E_xy||,
```
then (a≤Lsqrt{r_L c_L}), independent of volume. Use actual matrix blocks or certified sum over local terms; no volume-average argument. For a uniformly bounded-range coefficient expansion with a true scale-weighted row/column estimate (r_L,c_L≤epsilon/L), the same criterion applies. A sharper defect-specific option substitutes (||D_0^{-1}E||<1) and exact resolvent factors on the Q legs, but an unpriced kinetic coefficient or support locality alone does not provide it.

**Physical nonempty test chart.** For genuine compact fields in the same compatible gauge let (δ=max_ell||Ad(U_ell)−I||). Original Wilson spin projectors each have norm 1, so forward/backward shifts give (||E||≤8δ). Any native shortest axial route has length ≤2(L−1); unitary telescoping gives (||Q−Q_0||≤2(L−1)δ) by the same exact disjoint-cell row bound. Thus
```
L δ < min{1/(16 c), s/(32 c²+8 c)}
```
is a concrete sufficient condition for (ca≤1/2, b<s/2), nonzero rescaled covariance gap, and orientation via shrinking link geodesics to flat (stay in the contractible branch of the adjoint chart). This separates true auxiliary-source Q perturbation, allowed O(1) but quantitatively small, from the physical Wilson O(1/L) coefficient perturbation. Imposing global O(1/L) also on Q itself is unnecessarily strong. This is a genuine open neighbourhood on each finite torus, not a claim of useful probability in the actual thermal law or a uniform bound on arbitrary ordered source derivatives/force sectors.

## Exact zero-curvature counterexample to replacing it by plaquette-only

On the same physical AP side, take every spatial link I and every temporal link the same (h=\mathrm{diag}(e^{iπ/(2n_f)},e^{-iπ/(2n_f)})) in fundamental SU2. Every plaquette is I. The temporal Polyakov holonomy has adjoint eigenphases −1 on the two charged color lines (full winding fundamental angle π/2). Because the fermion AP factor is −1, transport around time on each charged line has **net periodic** sign. At m=0 there is a nonzero covariantly constant AP spinor ψ on that charge sector (or real invariant combination), and (Dψ=0) exactly. On each centered fine cell the true Q average of this covariantly parallel spinor telescopes along the actual signed transports, giving (Q^*Qψ=ψ). The original M still invertible: if Mx=0, Re⟨x,Mx⟩ is the sum of half covariant difference squares and ||Qx||²; x must be covariantly parallel and in ker Q, impossible. Hence (M^{-1}Q^*Qψ=ψ) and the physical Schur (S) annihilates (Qψ\ne0) exactly despite curvature zero. At negative mass m_L in the original O(L^-5) window the corresponding Schur eigenvalue is (L m_L/(1+m_L)=O(L^-4)) whenever M remains invertible; m=0 already suffices as a counterexample within the window. All diagnostics measuring deviation of plaquette holonomies from I vanish here; the actual flat connection need not be gauge-equivalent to the trivial connection. An AP-compatible gauge change cannot remove the Polyakov eigenphase, which is conjugacy invariant. The per-link adjoint chord is O(1/L) but with a constant not covered by the small criterion; order alone is insufficient.

Thus a scale-weighted coefficient/route estimate in an AP-compatible chart, or an independent holonomy buffer plus derivative estimates, is required. Neither a plaquette-only Healthy admission nor flat singular data control arbitrary interacting holonomy, while actual #149 requires all ordered source/RG budgets on the same represented law. No scans, samples, GPU or Git.
