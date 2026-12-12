# R166: sharp diffusive soft branch of the flat two-color retained Wilson Schur form

Original Wilson–Majorana D06 Issue #300 / PR #303, Renko6626, native geometry lane. Immutable input 1556255a724f3fecfb8132915f79cfef0457a1c2; frozen criterion 496b64b7c802cf87e13431a8b22630ea45a352a2. Inputs: mask_gap_review154.md 6f163c716e4761f1edce4de00e525286f8649507 (literal F4 colors), shared_tree_masks162.md f94a4b86077f7fdfcfa5b3c94702811c4bdc9fa0 (parity Bloch convention), retained_gauge_schur165.md 46278eb57ea0f650b9123cbc93c4525967306aef (finite-beta flat radial attenuation). Work per Lie component; multiply ranks by three for SU(2). No actual nonflat or source comparison is assumed.

## 1. F4 complement graph and its two parity components

Take even N≥4 in every direction and label the four positive axes by 0,1,w,w+1. At parity p in F2^4 let T(p)=Σ_i α_i p_i and s(p)=Σ_i p_i; the positive i-edge has color T+(w+s)α_i. Adding e_i preserves the color of that edge since it adds α_i to T and changes s by 1. Thus a held color defines a degree-one matching in the parity quotient, but each parity edge lifts both +i and −i on the actual lattice. For held colors {0,1} the two alternating cycles are
- 0000→1000→1010→1110→1111→0111→0101→0001→0000 (axes 0,2,1,3 twice);
- 0010→0011→1011→1001→1101→1100→0100→0110→0010 (axes 3,0,2,1 twice).
Each component has eight parities and a held line in every direction. All pairs reduce to this by translating by an even-sum parity q (shifts all colors by T(q), any F4 value obtained from a pair including axis 0), and permuting axes by multiplication of their α labels by a nonzero field element (scales colors). This conjugacy preserves the geometry and phase estimates, not just cycle counts.

The lift has exactly two connected components of size V/2, V=N^4. From any parity in one cycle one can follow at most four edges of that cycle to a parity of a held line of desired direction i, take +i twice, and retrace the translated path to obtain translation by 2e_i. Hence one reaches every even translate in that component. In the period-two Bloch convention, z_i=e^{ik_i}, k∈[-π/2,π/2)^4 on the 2π/N grid modulo π; on link coefficients d_0(k)ξ at parity v is z_i ξ(v+i)−ξ(v). For the translated path above, telescoping with unit phases gives |(z_i²−1)ξ(v)|≤C∥(d_0(k)ξ)|_held∥. For i of maximal |k_i|=r this is ≥cr|ξ(v)|. Thus the held gradient controls arbitrary ξ as ∥(d_0(k)ξ)|_held∥≥cr∥ξ∥, k≠0.

## 2. A sharper coercivity estimate separates the lowest alias

Let A vanish on all held-color edges in a Bloch fiber. Write A=h+d_0(k)ξ+w, where h is the complete ordinary low alias (constant in parity for each link direction), ξ is the scalar potential on high aliases only (mean zero in parity), and w is the sum of their transverse parts. Discrete Fourier Hodge on the fifteen high aliases k+πv, v≠0, gives ∥w∥≤C∥d_1(k)A∥: each high alias has at least one discrete derivative ≥√2, and the Fourier identity for the curl norm on the transverse subspace gives this estimate. We do not pay a factor r^-1 for w, and do not constrain h to be transverse. All parity norms in what follows have fixed dimension.

If axis i is a held line through parity v then the two successive +i edges at v and v+i both have A_i=0. Taking the first plus z_i times the second gives
\[
 (1+z_i)h_i + (z_i^2-1)\xi(v) + w_i(v)+z_i w_i(v+i)=0.
\]
Since |1+z_i|≥√2, it follows that \(h_i+(z_i-1)\xi(v)=O(\|w\|)\) for every such v. Taking one held line per axis gives \(|h|\le C(r\|\xi\|+\|w\|)\). A single held edge then gives \(|\xi(v+i)-\xi(v)|\le C(r\|\xi\|+\|w\|)\). Along each bounded parity cycle, ξ differs from its component mean c_j by this same bound. Both components have equal size and ξ has no low alias, so c_1+c_2=0.

Take i with |k_i|=r and use a held i-line in BOTH components. Subtract \(h_i+(z_i-1)\xi(v_j)=O(\|w\|)\) across those vertices. Since \(|z_i-1|\ge cr\), this gives
\[
  r |c_1-c_2| \le C(\|w\|+r^2\|\xi\|).
\]
Combining deviations within components and the zero mean gives \(r\|\xi\|\le C(\|w\|+r^2\|\xi\|)\). For r below a fixed positive threshold absorb the last term. Together with the estimate of h and bounded d_0, this yields \(\|A\|\le C r^{-1}\|d_1(k) A\|\). For r bounded away from zero use ordinary all-alias Hodge to bound its transverse part by \(C r^{-1}\|d_1 A\|\), and use the held gradient estimate of Section 1 on the gradient potential to bound the full A by \(C r^{-2}\|d_1 A\|\). On that compact r range this is the asserted bound with enlarged constant. In particular the squared coercivity is \(c r^2\|A\|^2\), rather than the \(c r^4\) estimate that would follow from losing an ordinary low-alias inverse before the held-gradient inverse.

## 3. Exact flat Schur spectrum and protection

For a first editable color E_1 and another editable color E_2, let \(Q_2(k)\) be the Schur on the second block of the Maxwell curl shape, i.e. \(\langle a_2,Q_2 a_2\rangle = \min_{a_1}\|d_1(k)(a_1+a_2)\|^2\). Single-color columns are orthogonal and have squared norm six (no two of one color share a plaquette), so the first-block minimizer is unique, with Hessian block 6I in this normalization. The previous bound for every trial gives \(Q_2(k)\succeq c r^2I\) for k≠0. At k=0 the held zero condition kills h by the two-step equation at z_i=1; ξ must be constant on each of the two parity cycles. The closed active-support fields on this fiber are thus exactly the gradients of the relative-constant component potential, one dimension. Its second-block restriction cannot vanish (otherwise a nonzero closed field is supported only in the first single color, impossible by its orthogonal columns). The same reasoning holds with the colors exchanged. Therefore the Schur kernel at k=0 has dimension one. The fifteen other eigenvalues of the 16-dimensional second block stay bounded away from zero locally by matrix continuity.

To bound the soft branch from above as \(r\downarrow0\), take \(\xi_0=+1,-1\) on the two held parity cycles, and form \(A=P_{\rm active}d_0(k)\xi_0\). On a held edge its discarded part is \((z_i-1)\xi_0(v)\), hence \(d_1 A=-d_1P_{\rm held}d_0\xi_0\) has norm ≤Cr. The second-block norm stays bounded below by continuity from the k=0 relative-constant mode. As an admissible trial for the first-block minimization this gives a Rayleigh quotient ≤Cr². Thus the unique soft branch is diffusive in the parity momentum. With three Lie components, all multiplicities are tripled. Summing Bloch grids in four dimensions gives
\[
   {\rm rank}\,1_{[0,\eta]}(Q_2) \le C(V\eta^2+1)
\]
for all η≥0 by increasing C for bounded-away-from-zero η. This scale is attained up to constants in the untrimmed system for small η above a fixed multiple of N^-2 by counting the soft branch. If links in either editable color are protected, at flat fixed data the admissible first minimization space shrinks, and the second trial space is a restriction; hence eigenvalues counted below η can only decrease in number by the min–max principle. No assumption of Bloch symmetry after protection is needed.

At flat held data, the finite-β pure-gauge retained form of R165 reweights minimized star terms by the common \(m_\kappa={\mathbb E}_{\rm vMF(6\beta)}c=1-O(1/\beta)\), keeping held-only terms. It is therefore relatively bounded by \(m_\kappa Q_2\) and \(Q_2\) after division by β, so the same estimates apply. Solving the actual retained \(\mu_*\) Hessian at that flat field only, R165's additive O(H) fermion term permits the shifted rank bound \(C[V(\eta+CH/\beta)^2+1]\), not positive coercivity at the smallest modes. Away from flat the compact Schur has nonlinear curvature terms, and R165 provides no probability of a uniformly flat comparison. Also this is a second-link Schur Hessian, not the two-mask evolution on the entire exact-curl Hilbert space (which has a large frozen kernel). No actual D06 source or angular estimate has been closed.
