# Full boundary Berezin polynomials at singular rough regions

24 November 2026, Pacific date. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, source agent. Parent: Issue 72.
Input: 8316bf4e302d1e3c734f433907e174c983628666.
Independent AI review is required. This is a local attachment theorem;
it does not award C14 or C15.

The first theorem applies to the actual grouped Gaussian on every
admitted collared history. Every rough field, source degree, and empty
coefficient is retained, including singular rough matrices. Its
interacting extension uses the same complete global input cap as the
C12 class. No lower bound on a rough Pfaffian occurs.

## 1. Actual matrix and finite coefficient budgets

Use \(G,D,\mathcal A,\rho,\beta,H,s,a\) and the good inverse from
[collared_good_compression.md](collared_good_compression.md).
The charge matrix \(C\) is the original unitary charge matrix within
each complete site. Put \(K=C\mathcal A\), the complete skew matrix.
Subscripts \(G,D\) specify its four blocks.

At radius \(s\) and support exponent \(128a\), an explicit common
canonical row, column, and rooted budget for the full actual \(K\),
uniformly over every compact history, is
\[
 B_A=144(k+1)eH\left[
 1+16\frac{1+11e^{-\beta/4}+11e^{-\beta/2}+e^{-3\beta/4}}
                  {(1-e^{-\beta/4})^5}\right].
\tag{1}
\]
Indeed a word of length \(w\) containing a fixed root has at most
\((k+1)(2w+1)^4\) initial endpoints. Use
\((2w+1)^4\le16(w+1)^4\) in the complete positive length series.
The factor 144 converts full spinor-color blocks. Supremize each
coefficient before summing it.

Keep every coarse field at a prescribed positive radius \(h_\chi\).
For the direct fine-to-retained source in the original kernel, a
conservative common row, column, and rooted budget is
\[
 B_Q=2^{16}\kappa_L L^{5/2}e^{(48\rho+16\beta)L}.
\tag{2}
\]
A fine-row history coefficient has weight \(L^{-2}\), and a complete
retained column has \(L^4\) fine endpoints. Their paths lie in the same
\(L\)-cell, including all intermediate roots. A specified root permits
at most 81 endpoint-cell choices under boundary conventions.
The scalar-entry conversion costs at most 144, and
\(81\cdot144<2^{16}\). Multiply the resulting \(L^2\) column/root
bound by \(\kappa_L\sqrt L\). The exponential pays the entire word,
its analytic coefficients, and its declared support. Fine rows cost less.

Let \(N_\eta\) be the actual full row, column, and rooted coefficient
norm of \(F^T\eta\), including every prescribed original source radius
and every source-map support. This is the C12 source-forest input.
All original coordinate sources may be used. Additional composites
remain as complete marked polynomials in the interaction.
A pointwise bound on \(F\) cannot replace this stronger source-map norm.
For the full left-placed source \(j^T\lambda\), use the budget
\[
 B_J=h_\chi B_Q+N_\eta.
\tag{3}
\]
The vector \(j\) contains the original blocking cross term and all
linear original sources, with their original signs.

## 2. Exact rough integration before a good Gaussian expectation

Use any fixed canonical fine-field radius \(h\ge1\).
Let \(V_D\) contain exactly those complete interaction atoms whose
declared support meets \(D\); \(V_G\) contains the others.
Keep every original tag. These atoms are even in the combined
fine/external algebra; their fine degree can be odd. The assignment
includes the full scalar coefficient, every higher degree, all source
contacts and composites, and every opposite reference correction.

Let \(N_D\) be the number of fine sites in \(D\), giving precisely
\(12N_D\) rough Majorana coordinates. Define their actual boundary
polynomial by the unchanged Berezin integral
\[
\boxed{\begin{split}
 R_D(\lambda_G;\chi,\eta)
 =\int d_{C,D}\lambda_D\,
 \exp\left[-\frac12\lambda_D^TK_{DD}\lambda_D
           -\lambda_G^TK_{GD}\lambda_D
           +j_D^T\lambda_D+V_D(\lambda_G,\lambda_D;\chi,\eta)\right].
\end{split}}
\tag{4}
\]
This is the full unnormalized polynomial. It remains meaningful at
singular \(K_{DD}\) and at zeros of its scalar coefficient.
The original charge-normalized orientation \(d_{C,D}\) comes from
the complete-site ordering; its scalar factor has modulus one.

The exact fine-field identity is
\[
\begin{split}
 &\int d_C\lambda\,
       e^{-\lambda^TK\lambda/2+j^T\lambda+V_G+V_D}\\
 &\quad=
 \int d_{C,G}\lambda_G\,
 e^{-\lambda_G^TK_{GG}\lambda_G/2+j_G^T\lambda_G+V_G}
                R_D(\lambda_G;\chi,\eta).
\end{split}
\tag{5}
\]
The original composed prefactor
\(c_L^{6V_c}e^{-\chi^TC\chi/(2c_L)}\), with
\(c_L=(1-L^{-1})/2\), multiplies both sides unchanged.
The full gauge action, normalized gauge kernels, and all Haar
integrations also remain. No source-dependent factor is commuted
through an integration on which it depends.

Assume the admitted C12 global cap at this same fine radius:
\[
 \sum_{Y:Y\cap D\ne\varnothing}
       \|V_Y\|_{{\rm env},h,1024a}\le B_VN_D.
\tag{6}
\]
This cap includes the actual field-dependent scalar terms and is
not inferred from a small-curvature bound.
For the reference Gaussian, \(V_D=0\) and \(B_V=0\).

Bare Berezin integration over \(12N_D\) generators has coefficient
norm exactly \(h^{-12N_D}\): it selects the complete top coefficient
with its original sign. The interior quadratic in (4) costs at most
\(6N_D B_Ah^2\), the crossing quadratic at most
\(12N_D B_Ah^2\), and the direct source at most \(12N_DhB_J\).
The complete exponential series and submultiplicativity therefore give
\[
\boxed{
 \|R_D\|_{{\rm env},h;\chi,\eta}
 \le h^{-12N_D}
       \exp\{N_D[18B_Ah^2+12hB_J+B_V]\}.}
\tag{7}
\]
No pairing bound or inverse is used. All incoming degrees and all
saturated coefficients remain. The radius on the remaining good
fields is exactly the same \(h\), with no hidden enlargement.

For connected \(D\), attach \(D\) itself once to the entire complete
list. Each original boundary, source, and interaction atom in (4)
meets that set. Its full background and source support remains, so
the resulting support is connected. Attaching \(D\) costs at most
\(e^{4a(k+1)N_D}\). The larger input exponents already pay all added
supports. Dropping \(h^{-12N_D}\le1\) yields
\[
 \|R_D\|_{{\rm anchored},4a}
 \le\exp\{N_D[18B_Ah^2+12hB_J+B_V+4a(k+1)]\}.
\tag{8}
\]
This proves a local full-source estimate for the actual grouped
matrix, with explicit Gaussian constants. It does not require the
nonvanishing all-compact fine Pfaffian used by the older one-step
density-ratio factorization.

## 3. Only the good block is inverted

The companion note proves that \(K_{GG}=C_G\mathcal A_G\) is
nonsingular with complete coefficient envelopes. The exact Schur
form is useful for checking normalization and signs. Write
\[
\begin{split}
 K_{\rm rough}&=K_{DD}+K_{GD}^TK_{GG}^{-1}K_{GD},\\
 j_{\rm rough}&=j_D+K_{GD}^TK_{GG}^{-1}j_G .
\end{split}
\tag{9}
\]
For any complete polynomial \(P\),
\[
\begin{split}
 &\int d_C\lambda\,e^{-\lambda^TK\lambda/2+j^T\lambda}P(\lambda;\eta)\\
 &=\frac{\operatorname{Pf}K_{GG}}{\operatorname{Pf}C_G}\,
       e^{-j_G^TK_{GG}^{-1}j_G/2}
 \int d_{C,D}\lambda_D\,
 e^{-\lambda_D^TK_{\rm rough}\lambda_D/2
                      +j_{\rm rough}^T\lambda_D}\\
 &\quad\times
 \mathbb E_G\!\left[
 P\bigl(\xi-K_{GG}^{-1}(j_G+K_{GD}\lambda_D),
                              \lambda_D;\eta\bigr)\right],
 \qquad \mathbb E_G(\xi\xi^T)=K_{GG}^{-1}.
\end{split}
\tag{10}
\]
The sources are left placed. The entire interaction is translated,
including all higher degrees and source-dependent terms. The complete
good Pfaffian and original good-source contact remain.

For real physical inputs the accretive homotopy from the identity fixes
\(\operatorname{Pf}K_{GG}/\operatorname{Pf}C_G>0\).
Neither \(K_{DD}^{-1}\) nor \(K_{\rm rough}^{-1}\) is used.
The physical rough polynomial may still have either sign or vanish.

The stronger inverse constants (27) in the companion note supply
the complete covariance coefficients at a fixed cut geometry for
the positive-interpolation Majorana forest in
[majorana_forest_before_compact_integration.md](../../../stage40_connected_20261124/quartic/majorana_forest_before_compact_integration.md).
Every covariance and shifted-source support must remain. Such an
attachment creates no new removed-Hessian rank and no new independent
rare event. The actual bad-event indicators, whose membership tests
read the full collars, must also retain their original footprints;
the fixed-geometry inverse bound is not a holomorphic bound on those
sharp factors. The later normalized good Gaussian expectation still
requires its actual radius test. In particular (7) does not prove it.

With \(\Lambda=\max\{1,\Lambda_{\rm row},\Lambda_{\rm root}\}\),
the exact row/root product rule bounds the two matrices in (9) by
\[
 B_A+3B_A^2\Lambda,\qquad B_J(1+3B_A\Lambda),
\tag{11}
\]
respectively. These are complete background-coefficient bounds at
the fixed cut geometry, with the indicator-footprint caveat above.
For the source term the root can lie in the crossing matrix, the
good inverse, or the original source map; all three placements are
included in the factor three.
The interaction substitution in (10) has residual good-row radius at most
\[
 \sqrt{2\Lambda}+\Lambda(B_J+B_Ah),
\tag{12}
\]
and rough-row radius \(h\). Equation (12) is a real additional input
test if (10), instead of the radius-preserving rough-first estimate
(7), is used for an all-degree interaction bound.
The small smooth mean theorem alone does not verify this boundary test.

## 4. Rooting the actual compact-core charges

Use the same multiplicative compact charges as the C12 forests.
They are joint-integral majorants with their original positive cut
matrices and hard-test labels, not pointwise bounds for indicators
and not probabilities in the signed spacetime law.

Put \(r=4R+4\). Group the original bad core into components on the
graph joining cells at maximum-coordinate distance at most \(2r\).
Its degree is bounded by
\[
 \Delta=(4r+1)^4-1=(16R+17)^4-1.
\tag{13}
\]
Their collars of radius \(r\) are disjoint and connected. A component
of \(n\) original bad cells has at most
\[
 (2r+1)^4n=(8R+9)^4n
\tag{14}
\]
collar cells, hence at most \(L^4(8R+9)^4n\) rough fine sites.
The older distance-two count \(624\) cannot be reused after this collar.

At a fixed full cut geometry expand all boundary and interaction
exponentials into ordered lists with their exact factorials.
Assign a selected quadratic or direct-source atom to the first collared
core containing one of its rough fermion endpoints. Assign an interaction
atom to the first core met by its full support, as in (6). Retain every
other core met by the complete background or source support. This uses
the row/column counts in (7) without charging an extra history-level
factor. Join complete support-overlap components
before integrating shared compact variables or taking a logarithm.
Crossing long-range quadratics and complete Schur chains remain.
They are not replaced by products of one-core values.
The rough Berezin integrations factor only after this exact joining,
when the remaining groups have disjoint rough coordinate sets.

Let \(q_{\rm compact}\) be an actually proved per-original-core-cell
charge for the complete positive compact envelope in question,
including the original positive-cut moment costs. Define
\[
 q_1=q_{\rm compact}\exp\left\{
 L^4(8R+9)^4[18B_Ah^2+12hB_J+B_V+4a(k+1)]\right\}.
\tag{15}
\]
Equations (7)--(8) supply the decorated-core weight \(q_1^n\).
No added source support is substituted for a cut footprint.
The constant is independent of exterior volume and starting free depth.

The number of connected \(n\)-cell cores at a fixed anchor is at most
\(\Delta^{2(n-1)}\), by depth-first traversal. A final support containing
the final root also contains its core anchor. Reserve two support
exponents to sum their separation. The exact rooted majorant is
\[
\boxed{
 \epsilon_{\rm rough}
 =\left(\frac{1+e^{-2a}}{1-e^{-2a}}\right)^4
       \frac{q_1}{1-\Delta^2q_1},
 \qquad \Delta^2q_1<1.}
\tag{16}
\]
This is the full list argument in
[rough_support_summation.md, Sections 3--5](../../../stage40_connected_20261124/compact/rough_support_summation.md),
with the actual new collar count (13)--(14).
For example the explicit input test
\[
 q_1\le\min\left\{\frac1{2\Delta^2},
       \frac a2\left(\frac{1-e^{-2a}}{1+e^{-2a}}\right)^4\right\}
\tag{17}
\]
implies \(\epsilon_{\rm rough}\le a\), and the complete overlap-tree
sum then has rooted norm at most \(\epsilon_{\rm rough}\).
Every original source, tag, compact variable, and positive cut matrix
remains. Only the original compact footprint pays the cut rank.

This is a quantitative substitution rule for a proved compact charge.
It does not assign the C12 one-step charge to a different multilevel
bad event. That requires the actual scalar argument for that event.
The positive good Pfaffian also depends on the retained rough variables;
it cannot be removed from the scalar measure when checking (15).
Nor are coefficients from different full cut geometries equated.

## 5. Exact obstruction to local physical normalization

There is no division of (4) by its empty coefficient on all rough
fields. Take a nonsingular full good block and a vanishing rough
Schur matrix \(K_{\rm rough}=0\). With a source for each original
rough coordinate,
\[
 \int d_{C,D}\lambda_D\,e^{j_{\rm rough}^T\lambda_D}
  =\text{the original orientation sign}\,
       \prod_{\alpha=1}^{12N_D}(j_{\rm rough})_\alpha .
\tag{18}
\]
The empty coefficient is zero; the fully saturated coefficient has
modulus one. There is no local Grassmann inverse of the empty
coefficient. Equations (4), (7), and (10) remain finite on the same
stratum and keep its saturated term.

This algebraic example does not assert that the chosen zero matrix is
a Wilson history. It disproves the universal normalization operation
at singular rough matrices. Actual physical zeros, whenever present,
must be treated by the same complete polynomial identity.

## 6. Remaining full C14 and C15 tests

The new proved statements are the actual collared good compression,
its coefficientwise inverse, and the complete radius-preserving rough
polynomial estimate (7)--(8). Equation (16) gives its explicit rooted
compact-charge interface.

The full construction still needs the same-measure scalar charge for
the actual multilevel history, the smooth-to-boundary mean/interaction
radius test, and the subsequent output-to-input coefficient tests.
The additive mass in the chosen reference is distinct from the
transported original bare-mass family; their complete difference
stays in the interaction and must satisfy its actual input test.
The full signed terminal normalizer and the physically renormalized
original source/composite dictionary must satisfy C14 on a mass domain
containing the interacting critical trajectory. Neither positivity of
the good Pfaffian nor a finite cost per rough cell proves that result.
The PR80/PR87 canonical-row and physical-source norm obstructions
remain. No operator-norm contraction of the physical mean is asserted.
