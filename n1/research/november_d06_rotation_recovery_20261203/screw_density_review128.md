# Independent R128 electric occupation-density addendum review

Original D06 Issue #300 / PR #303, same frozen acceptance and operator as screw_review128. Author candidate screw_density128.md Git blob cfd2e8ce1e784267a3c4863f756fe414720a9cb5, supplement to audited screw128.md fa338596c6254e23c0c4b3b6bfc5e9ac7d80f94c. **PASS** on the actual midpoint Born occupation-count bound and exact D_m amplitude localization; no conclusion on the size of the retained amplitude. No Codex or change of proof route.

## A. Dropping only tree-link contractions is justified on the physical chart

Choose three different spatial spanning trees for the three orientation tests. For orientation i take trees inside each perpendicular plane (N²−1 edges per plane), then the line of N−1 i-direction links joining the planes. Exactly N(N²−1)+(N−1)=V−1 links are fixed; precisely N−1 are i-links. The number L=2V+1 of free links includes all remaining noncontractible graph degrees.

For neutral Fock-valued smooth PW functions, tree evaluation at fixed identity tree links is isometric by gauge equivariance plus normalized Haar and unitary endpoint/Fock frame rotations, as proved in screw_review128 §2. In particular the tree-fixing rotation depends only on tree coordinates. A free-link convolution with Haar central kernel k(U_e^-1 V_e) commutes with endpoint gauge frames: both left translations and right translations (central for the latter) leave it equivariant. At fixed identity tree there is no substitution in a tree or Fock variable while integrating V_e. Thus it intertwines exactly with the corresponding central convolution on the free chart. The same statement for free n_e cutoffs follows by the character projector, or from bounded spectral calculus of the free Casimir. These equalities extend by density of smooth finite PW physical polynomials; the chart is root-equivariant L² (residual simultaneous root action), recovered from any such function by tree frames. No degree cost re-entering from a field-dependent Fock rotation on a free coordinate.

Each normalized single-link K is a positive contraction and commutes with all PW degree projectors. Since both link endpoint actions commute with K, all operators preserve Gauss. Before any enlargement, on the physical Hilbert space one has
```
 0 <= K P_S <= (product over free links K_e) P_S.
```
The right-hand side is trace-class after passing to the tree chart: on all free coordinates each full K has finite trace (factorial Bessel tail), and Fock is finite dimensional. Restricted to the root-equivariant subspace it is no larger in trace. Thus cycling the one-step positive finite trace against vF is legitimate, by trace-class continuity or monotone approximation by free PW spectral cutoffs. Replace vF by e^(CV) v I before enlarging, as in the earlier proof. On the enlarged root-unrestricted product space the majorant's diagonal is constant. Uncut link cost is the full normalized Wilson convolution's diagonal value exp(β)/a₀=Σ_{n>=0}(n+1)^2 k_n; this follows from absolute uniform character convergence or summing its complete PW basis. Cut cost ≤Σ_{n≤b}(n+1)^2≤(1+b)^3. At β≥1 the same Haar identity ball lower bound is a₀≥c exp(β)β^-3/2.

Combining with the same true X norm floor and M=2(N−1)N² selected independent *Haar* plaquettes of screw128 gives
```
 Pr(all n_e ≤ b on S) ≤ e^(CV) β^(3(L−M)/2) ((1+b)/sqrtβ)^(3|S|).
```
No substitution of a truncated or tree-gauge transfer for X^N, nor use of link probabilities as an independent law. Here the projector commutes with K but may fail to commute with X. All infinite free-link sums at a fixed cutoff are positive convergent traces.

## B. Density and the subthermal rate

For any fixed proportion ε>0, an event of at least εV low links in orientation i retains at least εV−(N−1) free low links. For large N use ℓ=floor(εV/2) in the fixed-subset estimate and sum at most 2^V subsets. Since (L−M)logβ=o(V), setting b=cε sqrtβ with cε sufficiently small makes the event exponentially small in V; the 1+b is absorbed by 2cε√β eventually. In the complementary high tail, B≤C V√β implies number n_e>C'√β in any orientation is ≤CV/C'. Combining with ε=δ/2 and enlarging upper threshold gives the stated ≥(1−δ)V regular degree links in each orientation simultaneously at 1−e^(−cV). A constant 3 from the union bound is absorbed by weakening c. This does not resolve counts in arbitrary microscopic subregions or conditional probabilities after fixing other measurements.

For b=β^α, 0≤α<1/2 fixed, the bracket in the logarithm per selected link costs at least (3/2−3α)log β−3log 2. Take ℓ=ceil(Cα V/logβ) for any sufficiently large fixed Cα; cofinally ℓ≤V−(N−1), and the prefactor and subset union exp[O(V)] are paid by the negative extensive exponent. The N−1 tree exceptions are o(V/logβ). All three planes' events are about commuting projection observables in the same physical probability, so the orientation-specific gauge charts introduce no simultaneous-observation assumption. Translation invariance of individual n_e within an orientation and count ≤V on a failed event give Pr(n_e≤β^α)≤Cα/logβ+e^(−cV), as claimed. This convergence is only logarithmic and is not a uniform per-link lower-degree gap.

## C. Exact D_m localization without energy commuting with degree

Let Q=(1−Re Uτ)^m, 0≤Q≤2^m I, and let P be the annulus projection or intersection with all orientation count events. Translations permute links within their orientation (signed AP spin translations on Fock do not change electric labels), so P commutes with Uτ and Q; parity also commutes. The physical finite-volume positive X is trace-class and N even. Put A=(1−Uτ)^m. Since Uτ is unitary, A* P A = P A* A = 2^m P Q. Therefore the HS amplitude identity follows by cyclic finite positive trace:
```
 2^(-m) ||P A X^(N/2)||_HS² = Tr[P Q X^N].
```
No [P,X] needed: the complementary error is Tr[(1−P) Q X^N], which is nonnegative and at most 2^m Tr[(1−P)X^N], because [P,Q]=0. Normalize by the same actual Z. Works equally in the complete true trace or the even projection (with that projection retained consistently); no zero bound for the retained HS expression follows from the proved occupation counts.

Independent verify_screw_density_review128.py pins both candidate blobs and passed nine explicit three-dimensional tree rosters, 512 exact noncommuting SU(2) subgroup endpoint-convolution equivariance controls, 150 diagonal dimension guards, and 100 exact positive matrix amplitude-localization tests in which P commutes U but not X. These finite checks do not simulate the continuum or prove physical momentum concentration.
