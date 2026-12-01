# Independent review of the stationary original-current Gaussian bound

25 November 2026 UTC; 24 November 2026 Pacific.
Human operator: Li Botao. Reviewer: ChatGPT, GPT-6 Astra Pro,
source agent, separately from the coordinating proposal and
scalar-energy derivation. Parent Issue 72; Wilson–Majorana.
Canonical input: 8316bf4e302d1e3c734f433907e174c983628666.

Reviewed proof:
[stationary_current_weighted_gaussian.md](../scalar/stationary_current_weighted_gaussian.md).
Reviewed Git blob: 4c81606c5ca86778e6e76ac4bf4df4a5c9a197f4.

**Decision: accept the complete real-background energy-weighted
original-current insertion through the stated fixed-radius
stationary Gaussian.** This includes its current-only constant
144, joint current/curvature constant 288, exact source contacts,
unchanged interaction radius and complete physical prefactors.
It does not establish a coarse Taylor-coefficient energy norm,
a bound on an unverified remaining interaction, or a physically
normalized critical source hierarchy.

This is an internal AI mathematical review, not external human
refereeing or formal verification. The curved-step agent separately
checked the source signs, canonical conversion and analytic scope
and communicated agreement; this is the written independent review.

## 1. Scalar energy and the original color/spinor rows

The already reviewed
[intrinsic-domain minimum theorem](global_stationary_minimum_small_curvature_review.md)
identifies the actual normalized scalar value with the global
minimum on its stated uniform real curvature domain. Since every
complete normalized kernel potential is nonnegative,
\[
 cS_W(U_{*,j})\le S_j^+(U_{*,j})
             \le\mathcal S_j(U_{*,j};\bar U).
\]
The four original clover leaves and their periodic multiplicities
then give
\[
 \sum_{x,\mu<\nu}
       \|F_{\mu\nu}(x;U_{*,j})\|_{\rm op}^2
       \le\frac{\mathcal S_j(U_{*,j};\bar U)}{2c}.
\]
This is a bound on the original fine curvature at the stationary
field. No terminal-current identification enters it.
At \(j=0\) this is the microscopic Wilson current. At a later
canonical depth it is the clover current of that actual step's
fine input. Identifying it with the fully transported microscopic
current requires the complete inherited source dictionary.

For the original anti-Hermitian clover and generator normalization,
the Euclidean color dual norm is exactly
\(\sqrt{-\operatorname{tr}(F^2)/2}=\|F\|_{\rm op}\).
Each fixed spinor row of
\(\gamma^{\rho\sigma}\gamma_\mu\) has Euclidean norm one for a
single plane. The two ordered orientations therefore give the
complete row bound
\[
                    2\sum_\alpha\|F_\alpha\|_{\rm op}.
\]
Every plane remains in that sum.

There are twelve original Majorana coordinates at a fine site.
The finite Euclidean-to-canonical row conversion is at most
\(\sqrt{12}\). It is applied to the complete current row; it
changes no field or interaction radius. Original forest rotations
preserve the preceding Euclidean norm. Thus the canonical current
row bound is \(4\sqrt3\sum_\alpha\|F_\alpha\|_{\rm op}\).
The ensuing two Cauchy–Schwarz inequalities give exactly
\[
 \left\|\sum_{x,\mu,a}\zeta_{x,\mu,a}
              \frac{(S_\mu(x;U_{*,j},\lambda))_a}{g}
       \right\|_{h_{\rm fine},\rho}
 \le\frac{12h_{\rm fine}}{\sqrt c}
 \left[\sum_x\left(\sum_{\mu,a}\rho_{x,\mu,a}\right)^2\right]^{1/2}
 \left(\frac{\mathcal S_j(U_{*,j};\bar U)}{g^2}\right)^{1/2},
\]
because \(4\sqrt3\sqrt6/\sqrt2=12\).

The inequalities \(uv\le u^2/4+v^2\) and
\(uv\le u^2/8+2v^2\) respectively give the constants
\(12^2=144\) and \(2\cdot12^2=288\).
The complete absolute exponential norm is legitimate in the
combined original Grassmann algebra: its even exponent commutes
with the other even source factors, and submultiplicativity
retains all scalar, odd-fine/odd-external and saturated coefficients.

## 2. Every curvature-pair mark and its exact energy share

For the complete anti-Hermitian clovers,
\[
 |\operatorname{tr}(F_\alpha F_\beta)|
       \le\|F_\alpha\|_{\rm op}^2+\|F_\beta\|_{\rm op}^2.
\]
The six diagonal marks contribute twice to their plane; each
off-diagonal mark contributes once to both planes. The actual
condition
\[
 \max_{x,\alpha}\left(
 2\rho^{\rm curv}_{x,\alpha\alpha}
 +\sum_{\beta<\alpha}\rho^{\rm curv}_{x,\beta\alpha}
 +\sum_{\beta>\alpha}\rho^{\rm curv}_{x,\alpha\beta}
                 \right)\le c/4
\]
therefore bounds their entire exponent by
\(\mathcal S_j(U_{*,j};\bar U)/(8g^2)\).
Together with the second Young inequality above, it uses exactly
one quarter of the stationary scalar energy. All six diagonal
and fifteen off-diagonal channels, including their orientation-odd
linear combinations, remain in the Taylor series.

For a common radius, \(2+5=7\) gives the stated sufficient
\(\rho^{\rm curv}\le c/28\).
The sixteen current components per site give
\[
 144\cdot16^2=36864,\qquad
 288\cdot16^2=73728.
\]
The corresponding number of fine sites is explicitly retained.
The theorem gives uniform density constants, not a
volume-independent norm for sources of fixed radius at every site.

## 3. The actual canonical Gaussian radius remains unchanged

I read the complete canonical Gaussian input in
[majorana_forest_before_compact_integration.md](../../../stage40_connected_20261124/quartic/majorana_forest_before_compact_integration.md),
equations (2)–(4), and the actual simultaneous constants in
[uniform_interacting_compact_component.md](../../../stage40_connected_20261124/compact/uniform_interacting_compact_component.md),
equation (12). They are exactly
\[
 \Lambda=\max\{1,C_{\rm guard}
                    (\Lambda_{\rm row}+\Lambda_{\rm root})\},
 \qquad
 h_{\rm ext}=\Lambda(432\sqrt3+1),
 \qquad
 h_{\rm fine}=\sqrt{2\Lambda}+h_{\rm ext}+1.
\]
The retained radius is two and the original elementary-source
budget obeys \(N_\eta\le1\). The factor 432 is twice the complete
forest/averaging budget 216. The charge inverse only permutes
canonical coordinates with unit phases.

The Gaussian substitution used for the bound is only
\[
 \lambda=\xi+\sqrt3G_*Q_0^\dagger\chi
                     -G_*C^{-1}F_R^T\eta,
 \qquad
 \mathbb E(\xi\xi^T)=G_*C^{-1}.
\]
It has the existing shift budget \(h_{\rm ext}\).
The new stationary-current polynomial is multiplied with the
entire actual remaining polynomial before this substitution.
Its canonical norm was already estimated at \(h_{\rm fine}\)
in Sections 1–2 of this review. No current-dependent shift is
inserted into the admission condition.

The full analytic skew Gram estimate gives
\((2\Lambda)^{k/2}\) for a selected Wick coefficient.
Expanding which fields use the original base shift gives
\[
       (\sqrt{2\Lambda}+h_{\rm ext})^k
                                  \le h_{\rm fine}^k.
\]
The Gram estimate is applied before the pairing sum.
Consequently no extra factorial is omitted, and every degree
of \(P_*R\) is covered at the same radius. The proof holds for
every actual \(R\) at its displayed norm; it does not replace
that norm by a bound that has not been established.

The common signed reference interval
\(|m|\le1/(8M_f)\), \(M_f=4374\pi^2\), is the actual interval
of the full stabilized lifted matrix. The opposite stabilizing
quadratic remains in \(R\). The first-step physical Wilson
specialization and later canonical references are distinguished.
This domain does not establish the location of the interacting
critical mass.

## 4. The source signs and complete interaction translation

The source column is left placed. The covariance
\(G_*C^{-1}\) is skew. Reordering the direct mixed term from
the base shift therefore gives exactly
\[
 -\frac1g\eta^TF_RG_*C^{-1}S_*^T\zeta .
\]
Gaussian completion of the new current mark has the quadratic
contact and the additional fine-field shift
\[
 -\frac1{2g^2}\zeta^TS_*G_*C^{-1}S_*^T\zeta,
 \qquad
 -\frac1gG_*C^{-1}S_*^T\zeta.
\]
The retained-field/current term has positive sign:
\[
             \frac{\sqrt3}{g}\zeta^TS_*G_*Q_0^\dagger\chi.
\]
These are precisely the complete contact and substitution terms
of equation (17) of the reviewed proof and the previously
reviewed stationary-source identity.

The substitution acts on every fine-field occurrence in \(R\).
Equation (16) bounds the entire right side of that exact
completion through its uncompleted polynomial on the left.
It does not claim a separate norm bound for the translated
interaction at a growing current-dependent radius.
The commuting curvature exponential multiplies both sides
unchanged.

The actual fluctuating current is kept by the exact product
of its stationary value and its complete difference. The
second factor stays in \(R\). This is valid because both
combined source/field exponents are even. The actual curvature
pair differences likewise remain in \(R\), with their own
required coefficient bounds.

## 5. Exact scalar factors and physical scope

The normalized Gaussian in the statement is auxiliary.
Its full scalar and base-source prefactor is still
\[
\begin{split}
 3^{-6V_c}\frac{\operatorname{Pf}(CL_*)}{\operatorname{Pf}C}
 \exp\bigg[
 &-\frac12\chi^TC(3\mathbf1-3Q_0G_*Q_0^\dagger)\chi\\
 &+\sqrt3\,\eta^TF_RG_*Q_0^\dagger\chi
 -\frac12\eta^TF_RG_*C^{-1}F_R^T\eta
 \bigg].
\end{split}
\]
It agrees term by term with the complete Majorana forest input.
The original side-three Majorana kernel supplies the exact factor
\(3^{-6V_c}\). The fine Pfaffian remains in the gauge density;
no physical retained Pfaffian or physical partition function
is divided out.

The original gauge-kernel baseline, stationary scalar factor,
frozen Hessian determinant, Haar factors and guarded Jacobian
also remain. The estimate pays one quarter of
\(\mathcal S_j(U_{*,j};\bar U)/g^2\) and leaves its other
three quarters in that same scalar factor. No field-dependent
normalization is silently canceled.

Finally, the energy estimate is pointwise at a real admitted
coarse field. The proof retains every formal fine-site, clover,
mean, inverse and source-map support, but does not bound their
complete absolute coarse Taylor sum by the real scalar energy.
At a flat real base that energy vanishes while a current's first
coarse derivative divided by \(g\) can be nonzero. Hence the
existing stationary-current analytic-radius obstruction is
unaffected. A physically normalized rough joining and every
next-input analytic/source hypothesis are still separate.

## 6. Verification and disposition

The reviewed proof's exact blob matches the identifier above.
The final scope clarification distinguishes the microscopic Wilson
current from later fine-input clover currents; its calculations
are unchanged from the separately checked preceding revision.
I independently checked its pinned current-energy, current-translation,
canonical Majorana forest and guarded-source inputs. Their current
Git blobs are respectively
40441c85f5f054f5c73ce456cb8df16ac10ed1e9,
21c07cb88364f14ef00262429d618aa64b5b1b51,
08960e226b35d863f765518642d6941dde22fb3e and
6fc4b75abe882cb535afa5c18d02b2cbfb5c740a.
I recomputed the row conversion, both Young allocations,
all seven pair incidences and the two uniform-site constants.
The proof uses the existing all-degree Gram argument; no
finite numerical example is asserted to verify that theorem.

The accepted result is a new bound for the original stationary
fine-current polynomial through one actual fixed-radius Gaussian.
The actual remaining density norm, real-to-analytic support
control, full rough-region integration, physical signed
normalization and interacting critical trajectory remain open.
B08, C14, C15 and the score 40 are unchanged.
