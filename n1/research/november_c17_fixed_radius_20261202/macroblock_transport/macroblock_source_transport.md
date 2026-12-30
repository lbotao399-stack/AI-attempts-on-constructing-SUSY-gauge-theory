# Uniform complete-source dictionary for literal Majorana macroblocks

## Source and exact scope

This is the bounded source-transport supplier for Issues #149/#151 and the November construction, on the original Wilson–Majorana route. Human operator: Li Botao. Actual author: ChatGPT GPT-6 Astra Pro, research context /root/rg_supplier. Main input is 3e6e980e15db69fdbd3c2ebe2d620229217efa3a. No ownership is claimed over #138. No milestone criterion or source family is changed.

The following source declarations were read:

1. Massive QCD, 53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7, proof/YM/Massive/RG/Exact.lean, lines 99–109, Transfer.conserves; RG/History.lean, lines 35–41, 57–63 and 89–95, Scheme.toStop, Scheme.carried, Scheme.conservation. These transport one complete density and every marked density with the same Berezin multiplier. They do not pay the quantitative next-input norm.
2. Chiral SU(5), 986dd35e0c0c930b90b0cd5886fb066ff7126be0, YM/CF/Vp929/Ledger/Economy.lean, lines 70–94, Rate.propagates and the threshold-selection part of Rate.pivotalLedger (complete proof through line 124). The latter chooses a sufficiently large patch ratio and retains the same earlier choices. It does not assert the required inequalities at ratio three.
3. Recipient #157, dcca26f87e9dd50114da3be53f0aa06591ec14cc, n1/research/cliff40_20261126/01/composed_kernel_and_gap.md, equations (1)–(9), (13)–(14). These fix the actual composed kernel, matrix contact, orientation and complete sources.
4. Recipient #290, 7ba7c2edc219d81a596c3af83bd25cc4ccea89ed, n1/research/november_c17_fixed_radius_20261202/fine_history_compensator.md, sections 1–3. This proves the two-stage source compensator and its contact variance. The present argument supplies arbitrary depth and a uniform rescaled history tube.

Every statement below is finite-lattice algebra or a deterministic bound on the stated gauge histories. Constants in the rescaled bounds are independent of macroblock depth and total volume. Probability and signed-integral estimates for that tube are separate.

## 1. Exact means, all contacts, and full source coefficients

Use the source's centered averages Q_1,...,Q_b at the actual successive gauge fields and set L=3^b, b>=1. Their cells are disjoint. The original physical mean and contact are

\[
 A_H=L^{-1/2}Q_b\cdots Q_1,\qquad
 c_{H,0}=0,\qquad
 c_{H,j+1}=\frac13I+\frac13Q_{j+1}c_{H,j}Q_{j+1}^{T}.
 \tag{1}
\]

Here transpose is on site/color and the spinor charge matrix C is unchanged. In particular, no spinor component is removed. Set c_H=c_{H,b} and c_*=(1-L^{-1})/2. The contraction of each Q_j gives

\[
 \frac13I\le c_H\le c_*I<\frac12I.
 \tag{2}
\]

For b=1 both sides coincide at I/3. The direct comparison mean A_D=L^{-1/2}Q_D uses the centered all-shortest fine paths in the same final cell and the same lifted temporal signs. Give this comparison the contact c_*I. This includes an additional independent normalized contact (L-3)/(2L) relative to the direct kernel's original I/L. That addition is part of the explicit comparator, not an identification of two original contacts.

For the complete left odd retained source ξ and the original full fine Majorana field λ, define the source polynomial

\[
 {\cal C}(\xi,\lambda)=
 \exp\!\left\{\xi^T(A_H-A_D)\lambda
             -\frac12\xi^T(c_H-c_*I)C^{-1}\xi\right\}.
 \tag{3}
\]

It multiplies the complete generating polynomial with mean A_D and contact c_*I into the literal one with mean A_H and contact c_H. The exponents have even Grassmann degree and commute. Thus the identity holds at every source degree, including maximal saturation. Multiplication by every original incoming interaction and source polynomial, followed by the original Berezin and gauge integrals, preserves the identity coefficientwise. It requires no inverse of a physical Dirac matrix and no division by any physical Pfaffian. In particular it holds on its zero set. At ξ=0 the factor is one, so all original unretained-source coefficients and the original partition are unchanged.

Equation (3) remains an identity on arbitrary actual intermediate gauge fields. The quantitative smallness assumptions enter only below.

## 2. An exact interpolation with a depth-independent positive contact

Retain the first b-1 kernels exactly. In the last kernel change its mean and contact to

\[
 \frac1{\sqrt3}Q_b\lambda_{b-1}
 +(1-t)(A_D-A_H)\lambda,\qquad
 d_t=\frac13I+(1-t)(c_*I-c_H),\quad 0\le t\le1.
 \tag{4}
\]

After integrating the b-1 intermediate fermion fields, the resulting mean and contact are exactly

\[
 A_D+t(A_H-A_D),\qquad c_*I+t(c_H-c_*I).
 \tag{5}
\]

Indeed the added fine-field term does not depend on an intermediate fermion, and adding the last independent contact adds precisely d_t-I/3 to the accumulated contact. For the last pin,

\[
 \frac13I\le d_t\le c_*I<\frac12I,\qquad
 2I<d_t^{-1}\le3I.
 \tag{6}
\]

Use its full normalized scalar Pf(C)/Pf(Cd_t^{-1})=det(d_t)^{1/2}; per retained site this is the square of the color determinant. Dropping it would invalidate (5). This gives a common real positive contact throughout the interpolation, at every b. The path and gauge histories in (4) are still the actual ones. The added fine-field term must be inserted before integrating λ.

## 3. Mean comparison on a coherent fine history

First let every intermediate link be the ordered straight product of its three predecessor links. Let δ_0 bound the operator norm of every adjoint fine plaquette chord U_p-I needed in the cell. The spin signs are carried on the cover.

For one coordinate of an endpoint y, write its unique balanced-ternary digits as a_0,...,a_{b-1} in {-1,0,1}. The coordinate endpoint and total hierarchical coordinate length are

\[
 y=\sum_{j=0}^{b-1}3^ja_j,\qquad
 n(y)=\sum_{j=0}^{b-1}3^j|a_j|.
 \tag{7}
\]

For a four-coordinate endpoint, sorting both the hierarchical path and a direct shortest path into the same independently uniformly chosen axis order, and then canceling adjacent backtracks, needs on average at most

\[
 \frac12\sum_{\mu<\nu}
       \{n(y_\mu)n(y_\nu)+|y_\mu||y_\nu|\}
 \tag{8}
\]

orthogonal unit-square swaps. Every swap costs δ_0 by telescoping unitary products. The sorting stays inside the final cell: each coordinate preserves its sequence of steps, and reordering only changes interleaving with the other coordinates. The two words have the identical cover endpoint and hence identical total thermal sign. No winding sector is omitted.

All endpoint coefficients have magnitude weight L^{-2}; the physical mean contributes L^{-1/2}. The squared norm of a row is bounded by the sum of squared norms of its endpoint blocks. Thus the root-mean-square of (8), over uniformly chosen endpoints, is the relevant constant, not a sum of absolute endpoint errors.

The exact one-coordinate moments are

\[
 \begin{aligned}
 {\mathbb E}n&=\frac{L-1}{3},&
 {\mathbb E}n^2&=\frac{5L^2-8L+3}{36},\\
 {\mathbb E}|y|&=\frac{L^2-1}{4L},&
 {\mathbb E}|y|^2&=\frac{L^2-1}{12},\\
 {\mathbb E}(n|y|)
 &=\frac{16L^3-13L^2-3}{156L}.
 \end{aligned}
 \tag{9}
\]

For the last identity, condition on the highest digit, with q=3^{b-1}. The zero digit contributes one third of the preceding mixed moment. Averaging the positive and negative highest digits contributes (2/3)[q^2+q(q-1)/3]. Summing this recurrence gives (9). The other four formulas follow from independent digits or the uniform distribution of y on [-(L-1)/2,(L-1)/2].

For an independent four-coordinate product distribution, a sum over six coordinate pairs has six diagonal squares, twenty-four ordered pairs sharing one coordinate, and six ordered disjoint pairs. Therefore the square expectation of (8) is one quarter of

\[
 \begin{aligned}
 &6({\mathbb E}n^2)^2
   +24{\mathbb E}n^2({\mathbb E}n)^2
   +6({\mathbb E}n)^4\\
 &+6({\mathbb E}|y|^2)^2
   +24{\mathbb E}|y|^2({\mathbb E}|y|)^2
   +6({\mathbb E}|y|)^4\\
 &+12({\mathbb E}(n|y|))^2
   +48{\mathbb E}(n|y|){\mathbb E}n\,{\mathbb E}|y|
   +12({\mathbb E}n)^2({\mathbb E}|y|)^2 .
 \end{aligned}
 \tag{10}
\]

Bounding the five moments by L/3, 5L^2/36, L/4, L^2/12 and 4L^2/39, respectively, makes (10)/4 at most

\[
 \frac{800233}{2336256}L^4<\frac9{25}L^4.
 \tag{11}
\]

Combining the complete endpoint weights, the squared row bound, and disjoint cells proves

\[
 \boxed{\|A_H-A_D\|\le\frac35L^{3/2}\delta_0.}
 \tag{12}
\]

This is a full site/color operator bound, tensored with the identity in spinor indices.

## 4. Every actual intermediate gauge field and its precise mismatch price

For an arbitrary real compact history, let η_j be the maximum operator-norm difference between the actual level-j oriented **adjoint link matrix** and the ordered product of the three level-(j-1) adjoint link matrices that it replaces, for 1<=j<b. All comparisons use common endpoint frames. In particular η_j is not a fundamental-representation quaternion chord. These are actual history errors, not integration variables set to zero.

A level-j link differs from its straight original fine predictor by at most

\[
 \sum_{k=1}^j3^{j-k}\eta_k.
 \tag{13}
\]

For a uniformly selected endpoint, the number of active coordinate digits at any level has mean 8/3 and second moment 8; different levels are independent. Consequently, for nonnegative level prices e_j,

\[
 {\mathbb E}\left(\sum_jp_je_j\right)^2
 =\frac89\sum_je_j^2+\frac{64}{9}\left(\sum_je_j\right)^2
 \le8\left(\sum_je_j\right)^2.
 \tag{14}
\]

Apply (14) to the right side of (13) and use the exact same endpoint row bound. Equation (12) becomes

\[
 \boxed{
 \|A_H-A_D\|\le
 \frac35L^{3/2}\delta_0+
 \frac{\sqrt2}{\sqrt L}
 \sum_{j=1}^{b-1}(3^{b-j}-1)\eta_j.}
 \tag{15}
\]

This bound explicitly retains every independently chosen intermediate field.

## 5. Quadratic contact defect and uniform history admission

Let δ_j bound the actual adjoint level-j plaquette chords in the final cell. Replacing its four links by predecessor predictors and tiling the resulting three-by-three square proves

\[
 \delta_j\le9^j\delta_0+
             4\sum_{k=1}^j9^{j-k}\eta_k.
 \tag{16}
\]

For a single ratio-three average, the variance identity for each averaged orthogonal transport is

\[
 I-\overline O\,\overline O^{T}
 =\frac12{\mathbb E}_{O,O'}(O-O')(O-O')^{T}.
 \tag{17}
\]

There are 1,8,24,32,16 offsets with respectively 0,1,2,3,4 active axes. The mean square relative permutation inversion counts are respectively 0,0,1/2,19/6,67/6. Thus their weighted average is 292/81. Equation (17), including its factor one half, gives

\[
 0\le I-Q_{j+1}Q_{j+1}^{T}
       \le\frac{146}{81}\delta_j^2 I .
 \tag{18}
\]

Subtract (1) from the flat scalar recurrence. Keeping the entire positive defect at every step and using the contractions Q_j yields

\[
 0\le c_*I-c_H
 \le \frac{146}{81}
       \sum_{j=1}^{b-1}3^{j-b}\frac{1-3^{-j}}2\,\delta_j^2 I .
 \tag{19}
\]

For a coherent history this evaluates to the explicit geometric sum

\[
 c_*I-c_H\le
 \frac{73\delta_0^2}{81L}
 \left\{\frac{L^5-243}{242}-\frac{L^4-81}{80}\right\}I
 \le\frac{L^4\delta_0^2}{256}I.
 \tag{20}
\]

The expression vanishes at b=1. At b=2 it is exactly (146/9)δ_0^2 I, recovering the prior two-stage contact bound. To obtain the last inequality drop the negative second term, use L^5-243<=L^5, and check 73*256<81*242.

More generally, admit precisely the following rescaled actual-history tube:

\[
 \boxed{
 L^2\delta_0+
 4\sum_{j=1}^{b-1}9^{b-j}\eta_j\le\varepsilon.}
 \tag{21}
\]

Equation (16) gives δ_j<=ε9^{j-b}. Applying (19)–(20) and then (15), with sqrt(2)/4<3/5, proves at every b

\[
 \boxed{\|A_H-A_D\|\le\frac{3\varepsilon}{5\sqrt L},
 \qquad
 0\le c_*I-c_H\le\frac{\varepsilon^2}{256}I.}
 \tag{22}
\]

The cap in (21) is on fine curvature and the complete history mismatch. A bound on final coarse plaquettes alone does not imply (21). For example, take two noncommuting constant adjoint rotations of order three in two spatial directions. Their ordered straight level-one predictors, and all later adjoint links, are the identity; every η_j and every final coarse plaquette chord vanish. Their fine commutator plaquette remains nonidentity. The exact replay includes this control. Any SU(2) lifts give the same adjoint example, with possible central straight-link products retained.

## 6. Complete exterior-source bound and the large-ratio order of choices

Use the source's exterior decomposition norm: an odd linear row at its declared radius has its Euclidean row norm times that radius, and decomposable products have the product of row costs; take the infimum over decompositions at each degree and sum degrees. This norm is submultiplicative by the wedge-volume inequality. Let r_ξ and r_λ be the retained and fine row radii.

One final macrocell has twelve retained Majorana coordinates. The exponent in (3) has norm at most

\[
 12r_\xi r_\lambda\|A_H-A_D\|
 +6r_\xi^2\|c_H-c_*I\|.
 \tag{23}
\]

The coefficient six is the number of skew pairs, with the full four-spinor, three-color field retained. From (22),

\[
 \|{\cal C}_X-1\|
 \le
 \exp\!\left\{
 \frac{36}{5\sqrt L}r_\xi r_\lambda\varepsilon
 +\frac3{128}r_\xi^2\varepsilon^2
 \right\}-1 .
 \tag{24}
\]

For a specified finite family of k marked macrocells, the complete product has exponent at most k times the exponent displayed in (24). All original fine source tags are spectators and retain their assigned radii. This is not an unrestricted fine-volume sum of all microscopic source tags at a fixed radius.

The order of choices required by the November donor is now compatible with this *source dictionary*: given a fixed patch threshold L_0, first choose b so 3^b>=L_0, and then impose (21). Equation (22) has no further loss in b. For coherent histories with fine curvature cap δ_0<=c(log B)^2/sqrt(B), one explicit sufficient choice for (21) is

\[
 B\ge\max\left\{1,\left(\frac{16cL^2}{\varepsilon}\right)^4\right\}.
 \tag{25}
\]

Indeed (log B)^2<=16B^{1/4} for B>=1: maximize t^2e^{-t/4}, obtaining 64/e^2<16. This is only a deterministic admission implication. It does not establish the probability of the tube, complement suppression, or the donor's remaining numerical induction inequalities.

## 7. Ordered supported jets without a hidden loss of depth

For the coherent original-fine-link realization, perturb each real fine adjoint link by ordered multiplicative Lie increments whose summed generator norms, including the complex parameter magnitudes, are at most s on that link. Every oriented perturbed link and its inverse then have norm at most e^s. Algebraic transpose remains the analytic extension of real transpose. Telescoping the four multiplicatively perturbed plaquette factors bounds every oriented, based fine plaquette chord by δ_z=δ_0+e^{4s}-1. A link-norm bound alone would not give this perturbation comparison. Every full hierarchical path has at most 2(L-1) fine links. In an elementary swap of the two-link pieces A and B, write A-B=(AB^{-1}-I)B. The prefix, B and suffix have the original total word length; no additional conjugation length is lost. The proof of (12), with that path-product norm kept, gives

\[
 \|A_H(z)-A_D(z)\|
 \le\frac35L^{3/2}e^{2(L-1)s}\delta_z .
 \tag{26}
\]

The algebraic variance identity (17) still holds. In the jth term of (19), each of the two paths in the local defect has fine length at most 4·3^j; replacing one coarse-axis inversion uses 9^j fine swaps without increasing those path lengths. Each suffix has length at most 2(L-3^{j+1}). The total fine length in the squared difference and the two suffixes is therefore at most 8·3^j+4(L-3^{j+1})=4L-4·3^j, which is at most 4(L-1). Hence

\[
 \|c_*I-c_H(z)\|
 \le\frac{L^4}{256}e^{4(L-1)s}\delta_z^2.
 \tag{27}
\]

No positivity assertion is made at complex links. The elementary nine-square tiling, now with the same path-product factors, proves (27) directly by lifting each covariance defect to fine paths.

For the uniformly rescaled fine-link tube take s=u/L^2 and δ_0<=ε/L^2. Then

\[
 \begin{aligned}
 \|A_H(z)-A_D(z)\|
 &\le\frac3{5\sqrt L}e^{2u/3}
       \{\varepsilon+4u e^{4u/9}\},\\
 \|c_*I-c_H(z)\|
 &\le\frac1{256}e^{4u/3}
       \{\varepsilon+4u e^{4u/9}\}^2 .
 \end{aligned}
 \tag{28}
\]

The constants are independent of b. For k ordered Lie increments whose summed per-link generator norm in each direction is at most v, take each complex parameter radius u/(kvL^2). The mixed Cauchy derivative costs (kvL^2/u)^k times the complete source bound obtained from (23), (26), (27). If the directions themselves have norm at most v/L^2, the price is instead (kv/u)^k. These are the actual physical and rescaled derivative prices; an unscaled derivative does not inherit a free L-independent bound.

Every coefficient depends only on the fine links in the full declared final cell. For polynomially growing directions from an external anchor, include their maximum on that cell explicitly in v. No anchor movement or support expense is absorbed into a volume-dependent constant. General independent gauge-history jets can be obtained by differentiating the exact finite expressions (1)–(5); the uniform complex estimate (28) is asserted only for the coherent fine-link realization.

## 8. Acceptance boundary and next physical estimate

The arbitrary-depth source identity, contact interpolation and bounds (15), (19), (22), (24), (28) are proved here. In particular (22) improves the earlier fixed two-stage dictionary into a family with constants uniform in b on the explicitly rescaled actual-history tube.

The original signed theory is still integrated over histories outside (21). Neither the signs nor the coefficient norm of that complementary integral have been estimated here. Even inside (21), (24) alone does not supply the normalized connected density bound required by the donor; the vacuum scalar, all generated interactions, source collisions and the same mass/coupling trajectory remain necessary. No full C14, C15 or C17 completion or score award follows from this source supplier alone. No Lean theorem is claimed.

The replay checks the finite contact and mean identities, exact moment and inversion-count constants, and noncommuting rational rotation fixtures. The analytic proof establishes the arbitrary-depth implication; the finite replay does not replace that proof or establish gauge probabilities.
