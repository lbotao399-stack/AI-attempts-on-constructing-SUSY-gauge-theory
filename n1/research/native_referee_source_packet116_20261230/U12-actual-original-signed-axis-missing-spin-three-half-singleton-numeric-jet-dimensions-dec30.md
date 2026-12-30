# Actual original signed-axis numerical contact count for the two missing spin-three-half multiplets

This calculation strengthens the previous rotation-covariant-only singleton argument directly on the original fixed prescription T before its finite Spin(4)-covariant change. Use original main4f1e0a9942dfad5a1d19be55a3e58a076a69f916, original Symmetry blob3d37f7dc1b91786a7556e9a66f32785911267f97, original FullAction Contacts blob8bfeb1bac0f827d795692e19a75b7237e6197959 and assigned tops, original current divergence and lowest odd representation. Its actual proper signed-axis symmetry is enough here; no ordinary Spin covariance of fixed colliding products assumed.

Consider the numeric scalar contact of one current divergence with one actual odd missing field U in (3/2,0) of charge +1, so the q undotted current contribution has charge -1, and the other chirality is excluded by charge. Weight caps k≤4 for normal derivative order. Proper inversion leaves q⊗U even and a derivative odd, so only k=0,2,4. Translation invariance with exactly TWO insertion positions identifies the contact jet space with homogeneous polynomials in ONE relative vector. The integer-spin tensor q⊗U=(1,0)⊕(2,0) is an honest representation of the proper signed-axis group H of order192 even though q,U separately require its lift. The two summons are the 3-dimensional self-dual two-form representation F+ and the 5-dimensional symmetric traceless square of F+. Thus the exact possible numerical coefficient multiplicities may be computed by finite group averaging, without choosing any spin lift for this even product.

For signed proper permutation p acting on e_i by s_i e_{p(i)}, construct its action D on the self-dual basis
e01+e23, e02−e13, e03+e12.
Each D is a 3-by-3 signed permutation matrix. The characters of the two components are
\[
\chi_1(h)=\operatorname{tr}D,\qquad
\chi_2(h)=\tfrac12\big((\operatorname{tr}D)^2+\operatorname{tr}D^2\big)-1.
\]
The degree-k symmetric power of the vector has monomial basis e^ν, |ν|=k. Its trace is exactly the sum of ∏s_i^{ν_i} over all ν fixed by permutation p. For the invariant coefficient count, average χ_j(h) times this trace over H; all characters real. This is the dimension of the fixed space because averaging the actual group representation is the orthogonal projection onto its invariants.

The exact finite script strict/check_original_signed_axis_spin_three_half_numeric_jets851.js (SHA256 2e4cc0896cb8841fffe7bbbea55fe7991ede68e3350f05766cecac3da78c97d3) enumerates all192 group elements. All arithmetic is exact small integers (the displayed divisions by2 compute integer characters). It checks the D representation is signed-permutation on every h. Exact counts:
| k | spin1 input | spin2 input |
|---|---:|---:|
|0|0|0|
|2|0|0|
|4|1|2|

Therefore even **original fixed T** has vanishing singleton numerical coefficients of orders 0 and 2 on these actual missing spin-three-half directions purely by its own proper signed-axis symmetry. At order4 there are precisely three proper-signed-invariant candidates before further reflection or Ward constraints. One spin1 example is the self-dual projection of the alternating two-form with entries p_i p_j (p_i²−p_j²); under signed coordinate permutations this is a genuine two-form, and on generic p its self-dual part is nonzero. Thus order4 cannot be killed just by replacing continuous Spin symmetry with discrete proper signed symmetry. One reflects the mirror calculation for the other chirality; a reflection can relate the two tables but does not justify independent zeros. The actual original order4 candidates are finite diagonal-jet detector readings that remain to be compared with the standardizing covariance change or solved by an enlarged Ward identity. In the named same-law Spin-covariant completed prescription all three disappear since continuous Spin Sym^k vector has equal left and right spins, unlike (1,0),(2,0). No claim about multiple insertion positions, whose momenta are independent, or altered hard-two law.


## Full 24-direction actual proper-signed singleton number roster

The same character count has two additional columns: χ_scalar=1 and χ_(1,1)=χ_Sym²(V)−1 (symmetric traceless vector tensor). By actual charge, q_L can read only the 12 odd field directions with the opposite charge: (1/2,0), (3/2,0), (1/2,1). Their respective output tensors q⊗U are
(0,0)⊕(1,0), (1,0)⊕(2,0), and (0,1)⊕(1,1). The opposite self-dual representation (0,1) has the same averaged multiplicity as (1,0) because swapping orientation induces an automorphism of the proper signed group and leaves the vector character unchanged. The extended exact script strict/check_original_signed_axis_all_lowest_odd_numeric_jets851.js SHA256 d19f4bc74d2e89bc928c8d5a77842f4b292012cae2ad372dd972475666efdbbd gives:
| k | trace (1/2,0) | missing (3/2,0) | mixed current (1/2,1) | total |
|---|---:|---:|---:|---:|
|0|1|0|0|1|
|2|1|0|2|3|
|4|3|3|5|11|
The mirror chirality table follows by the same orientation automorphism. The actual e=0 outer Ward relation kills the unique order0 number; up to reflection constraints the remaining fixed-original two-position numerical roster is therefore 3 order2 and 11 order4 scalar coefficients per chirality. The 3 order4 coefficients of the missing field have no continuous Spin analogue, while the trace and mixed current candidates reduce under ordinary Spin to (1,1) at orders2,4 or (0,0); the existing WardNumbers standard finite number change further kills those current coefficients at e=0. This table counts coefficient possibilities under actual proper signed axes + charge alone; it neither asserts they occur nor identifies the original fixed detector values, and reflection or other exact Ward relations may reduce the count. The complete actual original finite list is now explicit, rather than an arbitrary upper bound per component.
