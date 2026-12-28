# Actual physical Bochner–Martinelli contour on the selected separated fields: binary cohomological finite part

Dedicated lattice–holomorphic twist comparison. This gives a concrete geometric bridge for **q-closed** physical fields, without assuming the remaining microscopic E12.2 overlapping current contacts or an all-loop quantum chain comparison. Primary LLC v2 arXiv:2611.24160v2, exact main.tex03cf6561b8a6c42e03b77ed6a5c686c1da0d7363 at commit f927e3492c1c8b730026041478fcc8ab62741a4a, its Section6.6 eq-contour-product-definition, eq-ring-propagator-residue, eq-ring-sphere-homotopy, eq-normal-ordering-theorem. Actual lattice Symmetry blob3d37f7dc1b91786a7556e9a66f32785911267f97 Theorems1–4 and (3),(5); Expansion d30933e9051322c756825cefb24e514532ac7276 Theorems1–3 and Proposition3; Ring4629843c811d36c8e112872260f01e1b62331204 (same-handed scalar relation). Retain all stated original selected e=0, field/source and common-limit hypotheses.

## 1. The actual separated sphere is the LLC geometric contour, as a measure

Fix the complex structure adapted to the same physical undotted q=\(\mathsf Q_-\), and the matching LLC holomorphic coordinates \(z_1,z_2\) (the fixed linear spinor frame, with conjugate coordinates on the original Euclidean real slice). In ordinary Euclidean complex coordinates the normalized Bochner–Martinelli 3-form on the punctured four-ball is, up to its residue-fixed orientation, the form
\[
 K(z)=c\frac{dz_1\wedge dz_2\wedge
      (\bar z_1\,d\bar z_2-\bar z_2\,d\bar z_1)}{(|z_1|^2+|z_2|^2)^2}.
\]
Here the denominator is \((|z_1|^2+|z_2|^2)^2\), c chosen for \(\int_{S_r^3}K=1\); this is exactly LLC's residue-normalized \(\Omega\wedge[P_{0,\infty}]_\Omega\) after the declared linear coordinate normalization. It is a closed type-(2,1) form away from the origin. Its restriction to a centered real sphere is U(2)-invariant: the determinants of the holomorphic and conjugate factors cancel. Since U(2) acts transitively on the sphere and normalized rotation-invariant volume is unique, its restriction is exactly the normalized Euclidean angular Haar volume, with the sign fixed by residue +1. Thus it also agrees with the SO(4) angular average, even though the off-sphere form need only be U(2)-invariant. This is an equality of the actual boundary measure, not merely a cohomology equivalence.

For actual fixed physical local fields A,B, define beside distant separated words
\[
 C_r(A,B;z)=\int_{S_r^3}K(x)\,\overline O(A;\delta_{z+x})\,\overline O(B;\delta_z),
\]
and extend multilinearly with the uncentered identity field and its prescribed scalar convention. Expansion, Proposition3(a),(c), gives actual point values and joint limits for all distinct positions, uniform on a fixed annulus with positive margins, so this is the existing actual spherical average, with c2=0 and c1 a fixed unit vector in the original Ring prescription. No lattice action, gauge fixing, or identity subtraction is changed by naming the contour. For fixed finite r its integral and equality follow by smooth angular smears and the actual point limits. The LLC normal-ordering theorem concerns its own quantization; the same geometric kernel alone does not yet equate twisted and physical correlators.

## 2. Exact physical annular descent on separated fields

The original supersymmetry algebra (Symmetry(5)) has \(\{q,\bar{\mathsf Q}_{\dot a}\}=-a t^\nu_{-\dot a}e_\nu\). In the fixed adapted complex coordinates, the two resulting translations span the antiholomorphic coordinate directions. Include the exact derivative-profile sign \(O(Ve_\nu;g)=O(V;\partial_\nu g)\); choose the fixed linear combinations \(H_i\) of the corresponding physical charges so that on point fields \(\{q,H_i\}=\partial_{\bar z_i}\), with the actual spin/current normalization and phase. This is simply a linear inverse of the fixed nonzero translation-pairing matrix; not an independent charge rescale in any field comparison.

If \(qA=qB=0\) in the actual physical local null quotient, then beside all separated words the graded Ward identity gives
\[
 d_{\bar z_i} A=q H_i A .
\]
Writing \(F(x)=A(z+x)B(z)\), \(F^{(1)}=\sum_i d\bar z_i\,(H_iA)(z+x)B(z)\), assign the standard odd total sign when q passes its one exterior differential. Thus \(\bar\partial_x F=-qF^{(1)}\), with exactly the same convention as LLC eq-ring-descendant. It is valid on any annulus separated from B and all external W, using actual lower source fields \(H_iA\), no coincident product. The unit fields participate linearly.

Ordinary Stokes, or smooth cutoff integration by parts in x, gives for nested spheres (and any homologous positive-margin boundaries)
\[
 C_R(A,B;z)-C_r(A,B;z)
 =-q\int_{r<|x|<R}K(x)\wedge F^{(1)}(x).
\]
Sign: \(d(KF)=(-1)^3K\wedge dF\) since dK=0; holomorphic part of dF wedges to zero; \(\bar\partial F=-qF^{(1)}\); moving the odd charge across the degree-three K introduces minus. This is an equality of actual separated functional evaluations, not a postulated pointwise current contact. To justify distributional Stokes, first use smooth annular radial cutoffs, evaluate derivative fields by the original derivative profiles, then sharpen the cutoff using the uniform point limits of Proposition3. The smooth-smear identity holds by actual Ward/algebra on the specified separated words, and all tested profiles stay at a positive distance from B and W. No point charge has been multiplied by an overlapping support.

## 3. Actual local q-cohomological finite part of this binary contour

Let \(w_A,w_B\) be the fixed engineering bounds of the fields and \(w=w_A+w_B\) with its proper parity. Adjoin the physical identity to the centered quotient \(\mathcal P_w\), preserving its original uncentered scalar \(\xi_r=\omega(C_r)\). Choose a fixed reference and full finite separating tests in that quotient. At each r apply Expansion Theorem1 (all separated clusters), including point masses by Proposition3, with local order w. Its uniform error beside any such test is \(O(r^{1-\varepsilon})\), for arbitrary fixed small ε>0. Angular integration gives an actual local coefficient \(V_r\) in \(\mathcal P_w\) so
\[
 C_r=\xi_r\,1+\overline O(V_r;\delta_z)+O(r^{1-\varepsilon})
\]
in these word evaluations. To define a measurable/linear coefficient section without new renormalization, one can use the fixed finite separating Gram inverse at the original reference: apply it to the connected cluster correlators, as a continuous function of direction using the uniform original point limits. By the theorem this differs from any allowed local coefficient by the same controlled error; all profiles and null vectors are included. Higher-order expansions agree in the smaller quotient up to the stated small errors; the components of dimension >w vanish by the original power bounds. We do not assign a coincident value by independent averaging of unrenormalized fields.

Now take R/r in a fixed compact interval of [1,3], so the annular word \(H_iA(z+x)B(z)\) has both supports at distance comparable to r and dimension sum \(w+1/2\). Expand this annular primitive with order \(w-1/2\), using the parity change. Its measure \(K\wedge d\bar z_i\) scales with one extra factor r relative to the sphere. Therefore the word error after integrating is
\[
 O(r^{(w-1/2)+1-(w+1/2)-\varepsilon}\,r)
 =O(r^{1-\varepsilon}).
\]
The actual primitive local coefficient \(Y_{r,R}\) is in the parity-correct \(\mathcal P_{w-1/2}\). Apply q to its expansion by moving the charge onto each separated spectator W with the original Koszul sign; those fields form another fixed class for the Expansion bounds. Its scalar part has derivative zero. This does not differentiate an uncontrolled error with respect to x. Thus the exact annular identity gives
\[
 \xi_R=\xi_r,\qquad V_R-V_r=-qY_{r,R}+O(r^{1-\varepsilon})
\]
in fixed quotient coordinates. The scalar equality follows directly from uncentered Ward with W=1 and holds for all positive-separated annuli, not only asymptotically. Likewise \(qV_r=O(r^{1-\varepsilon})\), since applying q to the closed contour and moving it onto W yields zero. All finite-dimensional norm statements follow from the same fixed separating tests, not from a rate on arbitrary coincident words. For minimal dimension blocks with no possible local primitive, the theorem's lower empty expansion gives the analogous zero image case; for any nonconstant even/odd physical representatives here the relevant finite w is at least the allowed minimum.

Choose a fixed linear finite-dimensional splitting of \(\mathcal P_w\) into the q-image, a complement in the q-kernel, and a complement of the kernel; do not identify it with a new physical representative normalization. The projection to \(\ker q/\operatorname{im}q\) of \(V_r\) now has a limit as \(r\downarrow0\): along \(r_j=3^{-j}r_0\), the successive differences have summable norm \(O(r_j^{1-\varepsilon})\), and comparison of every intervening r with its adjacent radius gives the same limit. The small residual qV_r ensures the nonkernel component tends to zero. Thus the binary contour defines a finite local cohomological product
\[
 [A]\cdot_{\rm contour}[B]
  :=\xi_r[1]+\lim_{r\downarrow0}[V_r]\quad\text{in }\ker q/\operatorname{im}q
\]
where the bracket denotes the preceding quotient projection (since V_r itself need not be exactly closed at finite r). Any two admissible expansion choices differ by the original vanishing error, so the result is independent of that choice. Replacing A or B by an added q-exact local field gives, on the separated sphere, q of the corresponding primitive product with the other closed input (original graded sign). Expand it to w−1/2 and pass q onto spectators as above; its scalar value is zero by Ward, and its finite quotient part is exact. Hence the binary product is well defined in the indicated filtered physical local cohomology quotient. If a representative is exact only via a higher-degree primitive, perform the same argument in a larger common engineering block; the previously constructed coefficient is consistent under this inclusion by the original higher-order expansion uniqueness and vanishing of strictly above-total-weight components. Passing to the directed union gives a well-defined binary product on the full local q-cohomology of finite-dimensional fields (not a completion with unbounded-degree primitives). The unit is the actual physical identity: a contour about a constant factor gives that factor, and a contour averaging a single field tends to the same local field by the point-field continuity/derivative bounds. This proof neither asserts a globally canonical cochain multiplication at finite cutoff nor deduces associative/graded commutative triple-contact identities: these still need the original multi-contour/local-shell analysis. It is precisely a well-defined binary cohomological finite part from already proved separated data, at each finite engineering degree, keeping the exact scalar record.

## 4. Consequence for physical vs LLC marked chiral product

For the original dotted mass-bilinear (the reflected version of Ring Theorem2) the physical spherical contour is literally the BM boundary above. Ring proves its product is a fixed \(\xi_{\rm mirror}\,1\) modulo the local q image in the small-radius limit with the stated bound. Thus on this actual physical binary finite-part prescription the relation is **exactly**
\[
 [\bar\varphi]\cdot_{\rm contour}[\bar\varphi]=\xi_{\rm mirror}[1].
\]
After the same native/LLC single-field normalization, the formal LLC product relation for S=\(\partial c\cdot\partial c\) is \([S]\star[S]=0\), proved by the explicit pure-BF exterior primitive and all-loop marked counting in the corrected target note. LLC Section6.6 proves formal BM geometric product and marked graph product coincide on its own cohomology. Our direct equality of angular boundary measures and separated annular descent therefore identifies the **same geometric product prescription** on the physical closed inputs; it does not assume that the two quantized correlators agree. A nonzero original \(\xi_{\rm mirror}\) would be a genuine obstruction to exact physical ring equality in these fixed geometric and source conventions, invisible in formal weak coefficients; no extra arbitrary finite contact may be inserted into this contour comparison to change its identity scalar. A full physical-to-LLC filtered differential/product comparison at finite weak orders remains a distinct analytical problem, and evaluation of the actual \(\xi_{\rm mirror}\ne0\) remains open. Exact Z4 preserves the normalized bilinear distinction from the unit; we do not infer a neutral flat coefficient or E12.2 score.
