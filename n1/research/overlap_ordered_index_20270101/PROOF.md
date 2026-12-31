# From the occupied coefficient to a signed estimate

## 1. A statement before dividing by the vacuum

Fix the physical finite regulator at a single period and cutoff. Write $O$ for the original ordering operation and $b_U$ for the Berezin coefficient at zero mass. Let $g(U)$ be the gauge density, $\nu(U)$ the overlap index and $m(U)$ the number of modes in `modeCount`. All assertions involving the index below are on $g(U)\ne0$. This allows $b_U(1)=0$.

[Contact](OrderedIndex/Contact.lean) sends the ordering recursion to the exterior action by passing through [the quotient](OrderedIndex/Exterior.lean). In the term pairing the first letter with position $j$ of the remaining list (numbered from zero), the exterior erasure gives exactly $(-1)^j$ times the indicated contact, with the remaining order unchanged. With $l$ a list of slots, [Selection](OrderedIndex/Selection.lean) then gives

\[
  b_U(O(l))=i^{|l|}\,
  \operatorname{fockForm}(\operatorname{reference},
                           \operatorname{word}(l,\operatorname{original}(U))).
\]

The direction of the phase follows from the factor $(-i)^{|l|}$ for the tilted exterior word. Its nonvanishing allows the occupied selection theorem to be used on the ordered coefficient. A nonzero coefficient forces $\deg l=\nu(U)$, where each chirality supplies its signed unit. For $z\ne0$ multiply each input letter by the corresponding power of $z$ and extend multiplicatively to obtain $T_z$. Linearity now gives

\[
 b_U(O(T_zP))=z^{\nu(U)}b_U(O(P)).
\]

This is a statement about the action **before ordering**. An assertion that rotation commutes with the contact operator would require a different argument.

By [First](OrderedIndex/First.lean), some ordered insertion of exactly $m(U)$ rows has nonzero coefficient. Consequently invariance of every such polynomial under $T_i$ is equivalent to $4\mid\nu(U)$. The empty coefficient alone cannot supply the converse when there are zero modes.

## 2. The sharp finite restriction

Let $T=T_i$. The U02 relations give $\nu=m-4l$ for an integer $l\ge0$, even $\nu$, and $|\nu|\le m$. On this support the negative quarter determinant, $4\nmid\nu$, and $m\bmod4=2$ are equivalent. [Window](OrderedIndex/Window.lean) uses the determinant of the actual finite rotation.

The space `room n D` is spanned by slot words of length at most $\lfloor D/3\rfloor$. Length below $m$ has zero ordered coefficient. The [ambient slot criterion](OrderedIndex/Saturate.lean) is sharp. There is a polynomial in this space distinguishing $T$ from the identity under $b_U O$ if and only if

\[
 m\bmod4=2,\qquad 3m\le D.
\]

Indeed, the first nonzero row product has cost $3m$. Expanding in slot words and using the lower cutoff yields a nonzero slot word with length precisely $m$ and degree $\nu$. Conversely the length bound and the index law exclude every other case. These witnesses may depend on $U$. No claim of a common gauge-invariant smeared witness follows.

At dimension $d/2$ each raw gluino costs at least three in doubled units. Bosonic factors cost no slots. The derivative allowance in the actual renormalization can only decrease the cost. [Cost](OrderedIndex/Cost.lean) and [WordCost](OrderedIndex/WordCost.lean) prove the bound for the smearing, for centering and for the correction below. At total $D=\sum d_j$ the number of candidate exceptional counts is $\lfloor(D+6)/12\rfloor$. In particular, for $D<18$ only $m=2$, $\nu=\pm2$ can occur in the exceptional term, and for $D<6$ none can occur.

## 3. Why the single fields must be retained

Use the original link measure $\mu$ and the same $Z_0$ throughout. For a configuration-dependent polynomial $A$ put

\[
 d_A(U)=g(U)b_U(O(A(U))),\qquad
 E(A)=Z_0^{-1}\!\int d_A\,d\mu,\qquad
 B(A)=Z_0^{-1}\!\int {\bf1}_{4\nmid\nu} d_A\,d\mu .
\]

Evenness of the index gives **pointwise**
$2{\bf1}_{4\nmid\nu}d_A=d_A-d_{TA}$.
This proves integrability of the restricted coefficient for the good insertions directly, including where $g=0$. It neither divides by $b_U(1)$ nor needs a measurable enumeration of eigenvectors.

Write $C(A)=A-E(A)1$ and, for an ordered list $L$, let $P(L)$ be the product of the $C(A)$ in that order. Write $Q(L)=P(TL)$. Then $C(TA)=T C(A)+2B(A)1$. Define the polynomial-valued correction with a running prefix $H$ by

\[
 K(H,[])=0,\qquad
 K(H,A::L)=E(H Q(L))A+K(H\,T C(A),L).
\]

Expansion at the first field and induction, without reordering, give

\[
 E(HQ(L))-E(H\,T P(L))=2B(K(H,L)).
\]

Thus [the exact difference](OrderedIndex/Telescope.lean) is
$E(P(L))-E(Q(L))=2B(P(L)-K(1,L))$.
If $T A_j=z_j A_j$ and $\prod_j z_j=-1$, then $Q(L)=-P(L)$. It follows that

\[
 E(P(L))=B(P(L)-K(1,L)).
\]

Replacing the right hand side by $B(P(L))$ drops terms with coefficients measured in the **full** vacuum. Restricting that vacuum again would also change the formula.

## 4. Unrestricted coefficients and one marked difference

Let $S$ be the given ordered map, $t$ the label quarter turn, and $q$ its raw counterpart. [Reynolds](OrderedIndex/Reynolds.lean) averages the four maps obtained by iterating $S\mapsto q S t^3$ at every lattice and every derivative index. This produces $\bar S$ with exactly the original dimension and subpower type of bound. It fixes the already aligned maps. On a label of eigenvalue $z$, [Filter](OrderedIndex/Filter.lean) retains each coefficient of weight $z$ unchanged, and sets every other coefficient to zero. [Site](OrderedIndex/Site.lean) proves compatibility with the actual physical units, the covariant differences, and the site evaluation.

Write $A_j$ and $F_j$ for the insertions of $S$ and $\bar S$. Form

\[
 J=\sum_j\left(\prod_{a<j}C(F_a)\right) C(A_j-F_j)
                 \left(\prod_{b>j}C(A_b)\right).
\]

Here and throughout the products are ordered. [Splice](OrderedIndex/Splice.lean) proves $J=P(A)-P(F)$ by telescoping. The complete signed density of [Integrand](OrderedIndex/Integrand.lean) is

\[
  d_J + {\bf1}_{4\nmid\nu}\, d_{P(F)-K(1,F)} .
\]

It is integrable. Both summands vanish above $3m>D$. The restriction $m\bmod4=2$ applies to the **second** summand. Ordinary fields of index zero can contribute through the first.

The original fields order each site insertion separately. The full polynomial calculation agrees with those readings once the stencils are disjoint. [Separate](OrderedIndex/Separate.lean) uses the actual zero shift in the stencil theorem. [Remainders](OrderedIndex/Remainders.lean) fixes the compact separated tests, chooses a common dimension and a positive separation, and only then takes a sufficiently large period followed by a sufficiently fine lattice. Strict monotonicity carries this statement to both selectors. No diagonal limit is used.

For the prescribed projected labels of total character $-1$, the integral of the displayed density divided by $Z_0$ therefore equals the original ordered word eventually in the required order. Since the programme gives $Z_0\ne0$, the signed test in [Relative](OrderedIndex/Relative.lean) is exactly equivalent to the previous one. Cancellation is permitted. Bounding the two terms separately in absolute value is sufficient and can cost more.

## 5. A common family from the original filtration

Let $Z$ be a complex subspace of the original coefficient families stable under all four reflections and the quarter action $Q$. Suppose for $n\ge n_0$ the supplied map $R_n$ commutes with those operations modulo $Z$ on labels of dimension at most $n/2$. Assume every old-dimensional image of $R_{n+1}$ is represented by some image of $R_n$ of at most that dimension modulo $Z$. No independent parity hypothesis is needed. Indeed $Q^2$ is parity, and the parity error is the quarter error at $tV$ plus $Q$ applied to the error at $V$.

First use the original reflection and parity symmetrization. If it gives $S$, replace it by $(S+QS t^3)/2$. Parity equivariance makes this average quarter-equivariant. Antilinear reflections commute with the quarter operation on both sides, and the real half weight is preserved. The replacement changes no required class modulo $Z$. Averaging each filtration projection in the same way preserves its range constraint and its identity on the lower labels. These are the [lift](OrderedIndex/Lifts.lean) and [projection](OrderedIndex/Projectors.lean) steps.

Glue by retaining the preceding map on the lower projection and using the new layer on its complement. The recursion stabilizes pointwise, preserves the dimension and coefficient bounds and commutes exactly with both operations. The old-dimensional representation hypothesis gives the reverse inclusion of images modulo $Z$ by induction. For any subspace containing $Z$, containment of the glued image through dimension $n/2$ is equivalent to containment of the corresponding images for all layers $n_0,\ldots,n$. This is the scope of [exact_range](OrderedIndex/Exactly.lean). If an old label has character $z$, applying $\frac14\sum_{a=0}^3 z^{-a}t^a$ to its representative retains the same class and imposes that exact character. See [Requested](OrderedIndex/Requested.lean).

This supplies an algebraically admissible common map. Identifying it with a map satisfying all the physical estimates remains essential. The [supply theorem](OrderedIndex/Supply.lean) explicitly ties any use of the sufficient criterion to this very map. In particular it does not change the given comparison family inside a pre-existing proof.
