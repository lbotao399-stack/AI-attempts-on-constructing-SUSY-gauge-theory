# The remaining signed interface estimate

Fix a strict family $W$ at one period, reflection axis and
positive support margin. Let $P_{xy}$ be the
[paired, shifted packet](Packets.lean) with reversed reflected
word $x$ and upper word $y$. Include all order subtractions and
the scalar in the notes. Put $S=\mathrm{surface}$ and
$R=\log Z_u-A_d$ as in [the split](interface.md).

## The precise response

For $0\le t\le1$ and a real scalar insertion $L(U)$ write

$$
 I_t(P,L)=\int g_\beta(U)e^{R(U)+t S(U)}
 L(U)\,{\rm Ber}_{CD_u(U)}(P(U))\,dU .
$$

Let $Z_t=I_t(1,1)$ in this section and $Q_t(P)=I_t(P,1)/Z_t$.
[The path vacuum](Ratio.lean) is strictly positive on the even box.
For a direction $c$ form the real linear functional

$$
 F(L)=\operatorname{Re}\sum_{x,y}\bar c_x c_y
 \int_0^1\left(
 \frac{I_t(P_{xy},L)}{Z_t}
 -Q_t(P_{xy})\frac{I_t(1,L)}{Z_t}
 \right)\,dt .
$$

The [integrated derivative](Ratio.lean) gives
$F(S)=\operatorname{Re}c^*(Q_1-Q_0)c$. The [linearity proof](Impact.lean)
needs only continuous real marks. In particular $F$ kills
constants. The formula uses no pointwise division by a fermion
vacuum.

The subtlety is the imaginary part. Along the path,

$$
 e^{R+tS}= Z_u\,e^{(t-1)A_d}
 e^{-t B(U)}e^{-t B(\vartheta U)} .
$$

The last two factors can again be absorbed in the two words.
The middle factor is a real gauge and reflection invariant
mark. Swapping halves in [the pasted link coordinates](Pasting.lean)
proves [reality of the marked form](RealForm.lean), without
a sign assumption on its spectral expansion.
[The difference](RealChange.lean) and the actual shifted sharp
matrix are [Hermitian](Hermitian.lean) for all sufficiently
fine cutoffs. In particular an **upper** bound on $F(S)$
suffices. A large negative value helps the lower bound on $Q_0$.

The [positive endpoint](interface.md) gives $c^*Q_1c\ge0$.
For an entrywise tolerance $0<\rho\le1$, the
[relative comparison](relative.md) controls the shifted sharp
matrix by $Q_0$ times the positive ratio of the starting vacuum
to the sharp one. This ratio differs from one by at most
$\rho$. Thus $F(S)\le\rho$ bounds the distance of the shifted
sharp quadratic form from the nonnegative real axis by
$(\mathrm{price}(c)+2)\rho$ via [`SeaGrid.form`](SeaTransfer.lean).

## Why the site estimate is a lower bound

For $1\le k\le d$ define

$$
 h_k=-\sum_{i=0}^{d-k} w_{i+k}w_i,\qquad
 w_i=b_i(7/8)^i .
$$

Since $w_0=1$ and $w_j\le0$ for $j\ge1$, the cross term at
$i=0$ competes with the rest of the sum. The [tail bound](PairTail.lean)
and monotonicity of the magnitudes of the nonconstant $b_j$
give [the finite bounds](Spectrum.lean)

$$
 \tfrac{15}{64}|w_k|\le h_k\le |w_k|,\qquad
 \sum_{k=1}^d (k+1)h_k\le4 .
$$

The [constant harmonic](MeasureEdge.lean) has a constant site
trace, so its response vanishes. Grouping both triangles of
the square of coefficients then gives [exactly](Regroup.lean)

$$
 F(S)=-4u\sum_{k=1}^d h_k F(B_k^E).
$$

Hence [`NegativeBudget`](FaceLower.lean) at $B\ge0$ means

$$
 F(B_k^E)\ge-4(k+1)n^3 B\quad(1\le k\le d)
 \quad\Longrightarrow\quad F(S)\le64u n^3 B.
$$

A sitewise bound $F(B_k(x,\cdot))\ge-B$ on $E_k$ implies
the hypothesis by counting. The result only needs the bound
**after summation** over both interfaces at each range.

## Quantifiers still open

[`Deficit`](SmallDeficit.lean) asks, for each direction $c$,
for arbitrarily large integers $\ell$ such that there are
$C\ge0$ and $\epsilon>0$ with this bound at every sufficiently
fine cutoff. It uses

$$
 u=\ell\log(1/a),\qquad d=\lceil16u\rceil+1,\qquad
 B=C a^3 a^\epsilon .
$$

All ranges up to $d$ use the **same** constants. Since $na$
is fixed, [the total upper error vanishes](AreaCost.lean).
The [heat accuracy](LogGrid.lean) holds for all sufficiently
large fixed $\ell$ under the one-site hypothesis and coefficient
bounds. This order of quantifiers permits choosing a common
$\ell$ for all entries and the given direction. The
[half-step argument](powers.md) returns to the prescribed plane.
No estimate on $F(B_k^E)$ of this strength is assumed in the
finite decomposition or established by the area count.
