# Native-original derivative/curvature spinor channels

**Task:** [Issue #23](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/23), canonical E01, native-original only. Human operator: 李博滔. Calculation: ChatGPT / GPT-6 Astra Pro, derivative-tensor instance. The cubic module and the explicit Majorana-current contraction are separately checked by the cubic-tensor instance; independent acceptance is recorded separately. These are AI calculations and reviews, not external human refereeing.

**Inputs:** main `e8387786d2f736d44f940021a288f96c44c7aaa2`; canonical criterion and source pin `a25ea6491ecb34f4d2ba52b31e75d47cc308b63a`. The conventions and available statements are [supercurrent_channels.md, Sections 1–3 and 6](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/a25ea6491ecb34f4d2ba52b31e75d47cc308b63a/n1/supercurrent_channels.md), [plaquette_rotations.md, Sections 1 and 3](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/a25ea6491ecb34f4d2ba52b31e75d47cc308b63a/n1/plaquette_rotations.md), and their exact Clifford replay. No field, coupling, color metric or current normalization is changed.

The frame indices run from 1 to 4. The notation is the source's: the curvature is \(F_{\mu\nu}\), the adjoint Majorana gluino is \(\lambda\), its covariant derivative is \(\nabla_\mu\lambda\), \(\gamma(F)=[\gamma^\mu,\gamma^\nu]F_{\mu\nu}/4\), and \(n=(1,1,1,1)\). Clifford antisymmetrization has unit weight, as in the source. All displayed sums are explicit. The column numbers below are labels for coefficient tensors, not new physical fields or a change of normalization.

**Result.** There are eight derivative/curvature coefficient tensors for each derivative placement. Bianchi leaves fourteen independent derivative polynomials. Including the one axial-allowed cubic gives fifteen physical dimension-\(9/2\) polynomials before quotienting divergences or equations. There are four remaining classes after the explicitly stated classical quotients. The two previously known dimension-\(7/2\) relevant channels remain on the list. None is removed by assuming a quantum consistency identity.

## 1. Actual symmetry and a complete multiplicity bound

The exact coordinate group is ordinary \(S_4\), including odd permutations. For an adjacent transposition the charge-compatible lift is

\[
\frac{\mathrm i\gamma_5(\gamma_j-\gamma_{j+1})}{\sqrt2}.
\]

Conjugation sends \(\gamma_\mu\) to the permuted Clifford vector. Hence Clifford three-forms transform as genuine three-forms, including the sign of an odd permutation. They must not be replaced by a second copy of the vector representation.

The axial transformation is \(\lambda\mapsto\mathrm i\gamma_5\lambda\), while the divergence character is \(-\mathrm i\gamma_5\). A coefficient multiplying one gluino must therefore anticommute with \(\gamma_5\). Its Clifford components are precisely the one-forms and three-forms. This restriction follows from the actual axial law; it does not assume the false simultaneous-inversion symmetry of the original action.

The following character table is obtained from the actual permutation matrices. The derivative/curvature representation is the vector representation tensored with its second exterior power.

| Cycle type | Number | Vector | Two-form | Three-form | Derivative × two-form | Odd Clifford |
|---|---:|---:|---:|---:|---:|---:|
| \(1^4\) | 1 | 4 | 6 | 4 | 24 | 8 |
| \(2\,1^2\) | 6 | 2 | 0 | \(-2\) | 0 | 0 |
| \(2^2\) | 3 | 0 | \(-2\) | 0 | 0 | 0 |
| \(3\,1\) | 8 | 1 | 0 | 1 | 0 | 2 |
| \(4\) | 6 | 0 | 0 | 0 | 0 | 0 |

The source character is the regular character of \(S_4\). Therefore

\[
\dim\operatorname{Hom}_{S_4}
 \bigl(V\otimes\Lambda^2V,V\oplus\Lambda^3V\bigr)
=\frac{24\cdot8}{24}=8.
\]

Four maps have vector output and four have three-form output. Restriction to \(A_4\) would instead give \(24\cdot8/12=16\), an explicit negative control on omission of odd permutations.

## 2. Eight explicit tensors, with both placements retained

First put the derivative on the curvature. The eight columns are:

\[
\begin{array}{c|l}
1 & \displaystyle\sum_{\mu,\nu}\gamma^\nu
       \operatorname{tr}\bigl((\nabla_\mu F_{\mu\nu})\lambda\bigr)\\[2mm]
2 & \displaystyle\sum_{\mu,\nu}\gamma^\mu
       \operatorname{tr}\bigl((\nabla_\mu F_{\mu\nu})\lambda\bigr)\\[2mm]
3 & \displaystyle\sum_{\alpha,\mu,\nu}\gamma^\nu
       \operatorname{tr}\bigl((\nabla_\alpha F_{\mu\nu})\lambda\bigr)\\[2mm]
4 & \displaystyle\gamma(n)\sum_{\mu,\nu}
       \operatorname{tr}\bigl((\nabla_\mu F_{\mu\nu})\lambda\bigr)\\[2mm]
5 & \displaystyle\sum_{\alpha}\sum_{\mu<\nu}
       \gamma^{[\alpha}\gamma^\mu\gamma^{\nu]}
       \operatorname{tr}\bigl((\nabla_\alpha F_{\mu\nu})\lambda\bigr)\\[2mm]
6 & \displaystyle\sum_{\alpha,\rho}\sum_{\mu<\nu}
       \gamma^{[\rho}\gamma^\mu\gamma^{\nu]}
       \operatorname{tr}\bigl((\nabla_\alpha F_{\mu\nu})\lambda\bigr)\\[2mm]
7 & \displaystyle\sum_{\alpha,\rho,\mu,\nu}
       \gamma^{[\rho}\gamma^\alpha\gamma^{\nu]}
       \operatorname{tr}\bigl((\nabla_\alpha F_{\mu\nu})\lambda\bigr)\\[2mm]
8 & \displaystyle\sum_{\rho}\sum_{\mu<\nu}
       \gamma^{[\rho}\gamma^\mu\gamma^{\nu]}
       \operatorname{tr}\bigl((\nabla_\mu F_{\mu\nu}
                          +\nabla_\nu F_{\mu\nu})\lambda\bigr).
\end{array}
\tag{1}
\]

The other eight columns use the identical coefficient tensors and replace every

\[
\operatorname{tr}\bigl((\nabla_\alpha F_{\mu\nu})\lambda\bigr)
\quad\text{by}\quad
\operatorname{tr}\bigl(F_{\mu\nu}\nabla_\alpha\lambda\bigr).
\tag{2}
\]

In particular the two terms in column 8 receive the two indicated gluino derivatives separately. No derivative placement has been discarded.

All eight tensors are equivariant under every permutation. An explicit independence proof uses their integer coefficients on one derivative index and one ordered curvature plane. For vector columns 1–4, take output component 1 and the four inputs

\[
(\alpha;\mu\nu)=(1;12),(2;12),(2;13),(2;23).
\]

The resulting matrix and determinant are

\[
\begin{pmatrix}
0&1&-1&1\\
-1&0&-1&-1\\
0&0&-1&0\\
0&0&0&1
\end{pmatrix},\qquad \det=-1.
\tag{3}
\]

For three-form columns 5–8, take output component \(123\) and inputs

\[
(1;12),(1;23),(1;24),(4;12).
\]

This gives

\[
\begin{pmatrix}
0&1&1&1\\
1&1&-2&0\\
0&0&-1&0\\
0&1&0&0
\end{pmatrix},\qquad \det=-1.
\tag{4}
\]

Their disjoint Clifford degrees and the upper bound eight prove completeness. The replay verifies all 24 permutations directly with integer exterior coefficients. This is an analytic finite-representation proof with explicit nonzero minors, not a floating-point rank observation.

## 3. Total derivatives and algebraic Bianchi identities

For every coefficient tensor, the sum of the two placements is a total derivative because

\[
\begin{aligned}
\partial_\alpha\operatorname{tr}(F_{\mu\nu}\lambda)
&=\operatorname{tr}\bigl((\nabla_\alpha F_{\mu\nu})\lambda\bigr)
 +\operatorname{tr}\bigl(F_{\mu\nu}\nabla_\alpha\lambda\bigr),\\
\operatorname{tr}([A_\alpha,F_{\mu\nu}]\lambda)
 +\operatorname{tr}(F_{\mu\nu}[A_\alpha,\lambda])
&=\operatorname{tr}([A_\alpha,F_{\mu\nu}\lambda])=0.
\end{aligned}
\tag{5}
\]

There are eight independent total-derivative columns. This records them; it does not set a derivative to zero inside a quantum source product.

On the curvature-derivative placement only, column 5 is zero by

\[
\nabla_\alpha F_{\mu\nu}
+\nabla_\mu F_{\nu\alpha}
+\nabla_\nu F_{\alpha\mu}=0.
\tag{6}
\]

Column 6 minus column 7 is also zero. At the level of exterior coefficient tensors this is exactly \(n^\flat\wedge\iota_n\) applied to the three-form in column 5:

\[
n^\flat\wedge\iota_n(dx^\alpha\wedge F)
=n^\flat\wedge F
 -n^\flat\wedge dx^\alpha\wedge\iota_nF,
\tag{7}
\]

where \(n^\alpha=1\). The two independent equivariant Bianchi consequences exhaust this type of identity, since

\[
\dim\operatorname{Hom}_{S_4}
 (\Lambda^3V,V\oplus\Lambda^3V)
=\frac{4\cdot8+8\cdot1\cdot2}{24}=2.
\tag{8}
\]

The alternation map onto three-forms is surjective. Its twenty-dimensional kernel gives all first curvature jets subject to Bianchi. The replay restricts the eight maps to that exact kernel and obtains rank six, with precisely the two relations just displayed. Thus the two derivative placements give \(6+8=14\) actual polynomial channels.

## 4. Gluino equations: two separate, complete coefficient maps

A coefficient multiplying \(\not\nabla\lambda\) must be Clifford even. The complete equivariant map space from a two-form to Clifford-even matrices has dimension two. An explicit basis is

\[
\gamma(F),\qquad \gamma(n^\flat\wedge\iota_nF).
\tag{9}
\]

Their exact Clifford products are, in the gluino-derivative placement of (2):

\[
\begin{aligned}
\operatorname{tr}\bigl(\gamma(F)\not\nabla\lambda\bigr)
&=\text{column 5}-\text{column 1},\\
\operatorname{tr}\bigl(\gamma(n^\flat\wedge\iota_nF)
                         \not\nabla\lambda\bigr)
&=-\text{column 3}-\text{column 4}-\text{column 7}.
\end{aligned}
\tag{10}
\]

For example, on the coefficient with derivative index \(\alpha\) and curvature plane \(\mu<\nu\), the first identity is

\[
\gamma^\mu\gamma^\nu\gamma^\alpha
=\gamma^{[\alpha}\gamma^\mu\gamma^{\nu]}
 +\delta_{\alpha\nu}\gamma^\mu
 -\delta_{\alpha\mu}\gamma^\nu.
\tag{11}
\]

For the second, Clifford multiplication of the two-form
\(n^\flat\wedge(dx^\nu-dx^\mu)\) by \(\gamma^\alpha\) gives a three-form
\(-n^\flat\wedge dx^\alpha\wedge(dx^\nu-dx^\mu)\)
and vector
\(-dx^\nu+dx^\mu-(\delta_{\alpha\mu}-\delta_{\alpha\nu})n^\flat\).
These are exactly minus columns 7, 3 and 4. The replay checks every one of the 24 derivative/plane labels in the original gamma representation.

The multiplicity is exact: the two-form character paired with the even Clifford character gives \(6\cdot8/24=2\). There are no additional independent gluino-EOM coefficient maps at this engineering dimension.

## 5. Gauge equation: retain its nonzero cubic term

The two equivariant coefficient maps from the vector gauge Euler derivative to the required spinor are

\[
\gamma^\nu,\qquad n^\nu\gamma(n).
\tag{12}
\]

The same character calculation as (8), now using the vector character, gives multiplicity two. In the original physical-gluino normalization the continuum terms are

\[
\frac1{4g^2}\int F_{\mu\nu}^aF_{\mu\nu}^a
+\frac12\int\lambda^{aT}C\gamma^\nu
 \bigl(\partial_\nu\lambda^a
       +\varepsilon_{abc}A_\nu^b\lambda^c\bigr).
\tag{13}
\]

Using the unchanged Pauli generators, \(\operatorname{tr}(T_aT_b)=-\delta_{ab}/2\), differentiation with respect to \(A_\nu^d\) gives

\[
-\frac1{g^2}(\nabla^\mu F_{\mu\nu})^d
-\frac12\varepsilon_{dab}\lambda^{aT}C\gamma_\nu\lambda^b.
\tag{14}
\]

The color-matrix expression \(\lambda^TC\gamma_\nu\lambda\) has components
\(\frac12\varepsilon_{abd}\lambda^{aT}C\gamma_\nu\lambda^b\), because
\(C\gamma_\nu\) is symmetric and the fermions anticommute. Thus the full continuum gauge equation is

\[
\nabla^\mu F_{\mu\nu}
+g^2\lambda^TC\gamma_\nu\lambda=0.
\tag{15}
\]

The isotropic cubic contraction is Fierz zero:

\[
\sum_\nu\operatorname{tr}
 \bigl[(\lambda^TC\gamma_\nu\lambda)\gamma^\nu\lambda\bigr]=0.
\tag{16}
\]

The anisotropic contraction is the nonzero axial-allowed cubic from the [separate cubic calculation, Sections 3–5](cubic_basis.md):

\[
\operatorname{tr}
 \bigl[(\lambda^TC\gamma(n)\lambda)\gamma(n)\lambda\bigr].
\tag{17}
\]

Accordingly the curvature-derivative column 1 is a gauge-EOM term, but column 4 is related to **minus \(g^2\) times (17)**. It is not zero modulo the full gauge equation unless the cubic is also retained in that relation. Neither (15) nor its quotient is the full native finite-cutoff Ward identity: the regulator's extra gauge action, reconstruction, averaging and source terms remain in that identity.

## 6. Exact coupled quotient and explicit remaining classes

Use the sixteen derivative columns from (1)–(2), followed by the original trace cubic (17). This seventeen-column presentation retains Bianchi relations separately. The exact relation ranks are:

| Relations imposed | Rank in 17 columns | Remaining dimension |
|---|---:|---:|
| Bianchi only | 2 | 15 |
| Bianchi and all eight total derivatives | 10 | 7 |
| Add both gluino-EOM terms | 12 | 5 |
| Add the isotropic full gauge EOM | 12 | 5 |
| Add column 4 plus \(g^2\) times (17) | 13 | 4 |

The isotropic gauge relation is already implied by Bianchi, the first gluino-EOM relation and the appropriate total derivatives. No extra relation is counted for it.

Four representatives can be chosen as the curvature-derivative columns **2, 3, 8**, and the original cubic **(17)**. In the quotient all columns reduce explicitly:

\[
\begin{array}{c|l}
1 & 0\\
2 & \text{column 2}\\
3 & \text{column 3}\\
4 & -g^2\,\text{cubic (17)}\\
5 & 0\\
6 & -\text{column 3}+g^2\,\text{cubic (17)}\\
7 & -\text{column 3}+g^2\,\text{cubic (17)}\\
8 & \text{column 8}.
\end{array}
\tag{18}
\]

Each gluino-derivative column is the negative of the corresponding entry, by its recorded total derivative. The code constructs the thirteen independent relation vectors and appends the four representatives. The resulting exact \(17\times17\) determinant is **1**, for symbolic \(g\). It also constructs the four-component reduction (18), verifies that it annihilates every relation, and that it sends the four representatives to the identity matrix. This proves both spanning and independence without division by \(g\).

These four classes are the remaining symmetry-allowed potential breaking channels modulo the stated classical identities. This calculation does not prove that their coefficients occur in a quantum defect, that a nontrivial supersymmetry cohomology class is present, or that an allowed counterterm cannot remove them. Such statements require the actual quantum consistency and renormalization analysis.

## 7. Lower-dimensional terms, scope, and reproduction

The source's two dimension-\(7/2\) channels are retained:

\[
\operatorname{tr}\bigl(\gamma(\iota_nF)\lambda\bigr),\qquad
\operatorname{tr}\bigl(\gamma(n^\flat\wedge F)\lambda\bigr).
\tag{19}
\]

Their multiplicity is two under the actual full \(S_4\). The conditional consistency test in the source does not by itself remove these relevant coefficients on the fluctuating quantum measure. A traced single adjoint gluino or any iterated covariant derivative of it vanishes. Gauge invariance and engineering dimensions leave only \(F\lambda\), the two derivative placements above, and three gluinos through dimension \(9/2\), after the source's elimination of the algebraic auxiliary field. The [separate cubic calculation](cubic_basis.md) imposes the alternating adjoint color tensor, Majorana Grassmann signs, full Pin-lifted \(S_4\), and axial character.

This establishes the derivative part of the finite local operator classification. It does not replace E08's local renormalized insertion theorem, E10's quantum equations with contact insertions, or E15's consistency/anomaly theorem. Taking a classical quotient is not permission to set these operators to zero in arbitrary source correlations.

Run:

```sh
python3 -I -B n1/research/team_20261124/e01_native/derivative_basis.py
```

The exact replay verifies all 24 permutations, the character multiplicities, both determinant-\(-1\) coefficient minors, all Bianchi and Clifford products, the complete relation ranks and the determinant-one quotient. Its negative controls retain the doubled \(A_4\) multiplicity and the nonzero anisotropic cubic class. The first development run reached the Clifford checks but used structural rather than expanded equality of complex matrix entries; expanding the exact entries resolved that implementation-only assertion without changing any tensor, sign or theorem.
