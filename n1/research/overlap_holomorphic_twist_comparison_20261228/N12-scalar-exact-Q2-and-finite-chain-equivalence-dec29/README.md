# N12 exact first matrix, explicit formal Q2 completion, and the finite actual/formal chain comparison

Continuation of the physical-vs-holomorphic-twist comparison on the same pure 4d N=1 SU(2) theory. Under the original selected physical First/Product/Scale hypotheses, the complete N12 associated scalar classical cohomology has 23 classes; all first-obstruction images have been computed in explicit operation-defined B,S,J derivative-product coordinates, modulo tree boundaries, and normalized actual moving sources match this first matrix. Root independent exact rational residual replay: all 23 columns, D1²=0, total rank11, one surviving line represented by P0 = Π[B(p₂²S)(p₁²S)+2(p₂²B)S(p₁²S)]. The incoming rank4 becomes rank5 adjoining P0; P0 is not a D1 boundary. Actual moving representatives are corrected to a true associated-cycle, with the lower N8 correction separately recorded.

Formal pure BF Q2 benchmark from primary LLC: the exact normalized sign is fixed by Q0/g=δ (f=−ε relative to the raw color convention). The standalone exact QME check and explicit cocycle construction give P(t)=P0+tP1+t²P2, with 693, 7929, 2526 monomials and 68/25 nonzero primitive coordinates for P1/P2. Exact identities δQ2P0+Q1²P0=0, δP2+Q1P1+Q2P0=0; higher positive operations vanish by h-count on this word. Root independently reran the entire standalone rational checker from scratch, including full residual. The frozen report records the actual coordinates. This is a formal benchmark, **not** equality of raw physical coincident Q2.

Conditional exact same-grade comparison theorem: on each verified finite scalar associated N-grade through N=12, adapted tree/first/residual bases on the actual and formal complexes give an invertible moving U_l→Id with D_l U_l=U_l D^f(t_l), all literal finite maps. It improves rank parity, without assuming an analytic-in-t basis or fixed operator renormalization map. Exact lower N10→N6 physical NP extension from the earlier conditional ξ≠0 theorem obstructs global filtered equality with the purely perturbative diagonal theory. The comparison is not multiplicative and not the full semichiral ring or arbitrary raw Q_n. The original separated Ward remainder is below the second-positive scale, but actual coefficient/mixing/source transport must still be determined.

For the directed scalar low strip, exact Hodge and rank replay plus the finite grade bound and prior conditional NP arrow classify 0≤n≤3: only n0 chiral ring C[S]/(S²−ξ) under ξ≠0 and the original analytic assumptions. Higher low strip and higher A∞ source are separate work. Root replays in this directory verify characteristic-zero classical ranks with exact deficient blocks, explicit first matrix, formal Q2 completion, and n≤3 additional high zeros. Independent mathematical/sign peer receipts preserved; the Q2 coefficient routing is specified in primary immutable paper and full exact algebra replay, not a physical Q2 measurement. No diagnostic score change or unconditional physical existence assertion.

## Replay

The included hodge14.py is the pinned original byte-exact source (SHA256 249f5b3834cf83759be600c57abf05274c1288b7f72db5c2732d00628aafd462). From this directory:

```sh
sha256sum -c SOURCES.sha256
python3 -I -B check_twist_comparison_N12_scalar_exact_classical_hodge_dec29.py hodge14.py
python3 -B check_twist_comparison_N12_scalar_physical_formal_first_obstruction_rank_dec29.py
python3 -I -B check_twist_comparison_N12_full_scalar_D1_matrix_and_explicit_survivor_dec29.py hodge14.py
python3 -I -B check_twist_comparison_N12_explicit_formal_Q2_completion_dec29.py
python3 -I -B check_twist_comparison_low_scalar_n_strip_high_roster_dec29.py hodge14.py
python3 -I -B check_twist_comparison_scalar_n3_strip_high_roster_dec29.py hodge14.py
```
