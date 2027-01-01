# The square of X from the supercharge and a one-loop join

Use the [fan differential and the first-partner convention](quantum-q.md), so $X=X_2+hX_1+h^2X_0$. The square is tested by $F_h=f_2+h f_3+h^2 f_4$ with each row on its indicated even-letter count, as in [the boundary calculation](detector.md). Use scalar projection in $(6,6)$ after each multiplication. This note uses no two-loop **product** kernels. It does use $q_2$ of the supercharge.

**Result.** For the class of [separated chain products](separated.md) at a nonzero displacement from the origin,
\[
                     F_h(M(X,X))=\frac34 h^2 .                         \tag{1}
\]
For the normalization of the hidden-product certificate, where the input equals $2X$, the answer is $3h^2$. The test is nonzero on cohomology. This is an independent way to recover that projected square. It gives no value for the condensate or the physical product without a comparison. Sections 2–4 give a finite sufficient condition for the same result without the general rigidity theorem.

## 1. A choice of representative

Take displacement $(1,0)$ on the first factor, zero on the second. Simultaneous dotted rotations commute with the differential and leave the inputs and final scalar test fixed. The complex rotation group is transitive on nonzero displacements. By uniqueness up to homotopy it suffices to use this chart and one normalized product. Normalized means the higher coefficients vanish if either input is the unit.

At order one use the single join $J$ in [descent.md §1](../overlap_quantum_supercharge_rigidity_20261229/descent.md) with the product sign of §4 there. In our units the join of two letters at $z,w$ is
\[
            -\frac{2}{z_1-w_1}\int_0^1
                \partial_2 Z(w+t(z-w))\,dt.                           \tag{2}
\]
The output carries the bracket of the input colours. Use the trace-dual basis on ghost slots as in the charge formula. The field $Z$ is even for two even inputs and a ghost for one ghost. The two-ghost join vanishes. Differentiation in the two input coordinates precedes setting their positions. All unselected left letters are translated with the left insertion.

At order two take $J^{[2]}$, the sum over unordered matchings of two disjoint joins, and add a map $K$ of order at most three before translation. To see existence, at order four in selected letters the defect from $q_1 J-J(q_1)_\otimes$ consists of one join and a cross triangle on the two unused slots. Internal triangles cancel by translation covariance. Terms where the triangle and join overlap select at most three letters. For the order-four symbol of $\partial_0 J^{[2]}$ the tree differential acts on either join, giving minus the cross triangle there by the first-order identity. These multiplicities agree since one of the two unordered joins is now distinguished. The same sign follows by moving each active pair to its position first, as the join is even. $q_2$ selects at most three letters. The remaining defect is tree closed, of order at most three and letter shift $-1$. Apply (2) of the separated theorem in the normalized complex. This gives the stated $K$. Higher orders are immaterial for the test since the even count then falls below two.

## 2. Eliminating the unknown connected term

Write $x=X_2,m=X_1,n=X_0$. At the projected grade the tree product is ordinary multiplication. Form
\[
\begin{aligned}
 P_0&=x^2,\\
 P_1&=xm+mx+J(x,x),\\
 A&=xn+nx+m^2,\qquad B=J(x,m)+J(m,x),\qquad C=J^{[2]}(x,x),\\
 P_2&=A+B+C+z,\qquad z=K(x,x).
\end{aligned}
\]
Every expression on the right includes the projection. Charge closure implies
\[
 \delta P_1=-q_1P_0,\qquad
 \delta z=-\delta(A+B+C)-q_1P_1-q_2P_0=:R .                          \tag{3}
\]
This determines the **entire** scalar $z$ in the following subspace.

Let $W$ be the span of possible $z$ from any mixed kernel with the stated order and shifts. A two-to-zero term would consume two even letters. The residual word lacks two second-direction derivatives, which cannot come from translating along direction one. Three-to-one terms use either three even letters or two even letters and one ghost. The two even letters are undifferentiated. For each choice of input types, indices and groups the colour tensors are spanned by the three pairings of four adjoint indices. Indeed the tensor square of the spin-one representation has three distinct irreducible summands, each once. Symmetrize equal even slots from the same factor. Use the same coefficients for every placement of the indicated selection in the inputs.

If the selected letters have total derivative orders $(i,j)$, the only output indices required before scalar projection are
\[
                       (i+2-t,j+2),\qquad 0\le t\le i+2 .
\]
Multiply by the order-$t$ Taylor coefficient of the remaining left letters. These rules exhaust the contributions to the weight-zero component. Project to scalars by the raising and lowering formula of [the charge note](quantum-q.md) through spin six. The program uses 34 nonempty columns. Exact elimination gives
\[
                       \dim W=18,\qquad \operatorname{rank}(\delta|_W)=18.
\]
Appending the 2096-term $R$ leaves the latter rank unchanged. For just the value of the square solve $l\delta|_W=f_2|_W$. A ten-coordinate row suffices. The results are

| contribution to the coefficient of $h^2$ | value |
|---|---:|
| $f_4 P_0$ | $13/18$ |
| $f_3 P_1$ | $0$ |
| $f_2 A$ | $-7/36$ |
| $f_2 B$ | $0$ |
| $f_2 C$ | $-1/36$ |
| $lR$ | $1/4$ |
| sum | $3/4$ |

For (2) expand the simple pole and the output separately. If the selected derivatives are $(i,j),(k,l)$ and $a,b$ first derivatives land on the pole from the two respective inputs, its Taylor factor with the Leibniz multiplicities is
\[
 (-1)^a\binom{a+b}{a}\frac{i!k!}{(i-a)!(k-b)!}.
\]
The output translation of order $v$ contributes $\mathrm{Beta}(i-a+j+v+1,k-b+l+1)/v!$. The displacement power is $v-a-b-1$ and the output indices are $(i+k+1+v-a-b-1,j+l+1)$. For a double join each nonzero pair on $x,x$ has at most one first-direction derivative, so its minimum power is at least $-2$. Thus powers through two suffice for the other join. For a single join even on the corrected inputs only powers through zero are required. The negative of the sum of powers is supplied by the spectator Taylor coefficient, which must be nonnegative.

## 3. A test using only subspaces at both orders

There is a variation where the coefficients of the first correction and even the three coefficients in front of $A,B,C$ are free. Let $W_1$ be the span of $xm+mx$ and of all possible single joins on $x,x$. For the latter use the unique equivariant bracket up to scale and the same construction as for $W$, now with indices $(i+1-t,j+1)$. Let $W_2=W+\langle A,B,C\rangle$. These spaces use the **shapes** of the one-loop joins on the corrected inputs and of the disjoint joins. This restriction is important. It does not allow arbitrary replacements of $B,C$ by unrelated kernels.

Consider the joint map on $W_1\oplus W_2$
\[
            T(u,v)=(\delta u,\ q_1 u+\delta v).
\]
The two spaces have dimensions six and 21, and $T$ has rank 27. The vector $-(q_1P_0,q_2P_0)$ is in its image. Thus the charge equations alone fix $u,v$ in these spaces. They need not be computed individually. A [19-term row](separated_row.json) $L$ satisfies
\[
                 LT(u,v)=f_3u+f_2v,\qquad
                 (f_4-L(q_1,q_2))P_0=3/4 .                           \tag{4}
\]
The two outputs of $T$ are distinguished by their different word lengths. The [script](separated_square.py) constructs the spanning columns, checks their colours and weights, solves by rational elimination and verifies the row on every column. It also verifies $P_1\in W_1$. No assumption about extending the chain product to all grades is required for (4).

**A failed relaxation.** Allow the single join on $x,m$ and the one on $m,x$ independent coefficients in every channel of the single-join construction. These columns span 24 dimensions including $B$. Now the enlarged second space has dimension 41. The joint map has rank 38, and adding the functional $(f_3,f_2)$ as a row raises its rank to 39. Thus some element of the kernel changes the detected value. One cannot infer (1) from just the two closure equations on this pair with this freedom. The countertest imposes no chain identity on other pairs.

## 4. The physical implication and precision

Use a charge identification with the fan differential on the relevant grades at $h=h_\ell\ne0$, allowing an overall differential scale. Write $D_b$ for the scalar even-count components of the pulled-back physical product on the matched $X$ inputs, at output grade $(12,4)$. It is a cycle under the binary hypotheses of [filtered.md](filtered.md). One may subtract arbitrary boundaries before the following test. At most four even letters occur here. Exactly,
\[
 \frac{F_h(D)}{h^2} =
     (f_4-L(q_1,q_2))D_4
       +\big((f_3,f_2)-LT\big)(D_3/h,D_2/h^2).                      \tag{5}
\]
Indeed the two components of closure at even counts three and two give $T(D_3/h,D_2/h^2)=-(q_1 D_4,q_2 D_4)$. Extend $T$ by its same formula to the ambient spaces.

Consequently it suffices that $D_4=P_0+o(1)$ and
\[
       \operatorname{dist}(D_3/h,W_1)+\operatorname{dist}(D_2/h^2,W_2)=o(1).
\]
All norms on these fixed finite spaces are equivalent. Only the displayed linear combination of errors in (5) actually needs control. There is no required estimate on the coefficients **along** the subspaces. Under this condition (5) tends to $3/4$, so the physical square is nonzero. Together with nonzero chiral square and the physical hypotheses of [weight-four.md](weight-four.md) this gives both remaining arrows. Establishing the condition for the actual continuum product remains open. In particular the mere existence of near-identity charge coordinates supplies no rate on the transverse errors.
