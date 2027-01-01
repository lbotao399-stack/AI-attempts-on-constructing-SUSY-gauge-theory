# A finite set of readings for the low fields

## Statement and the input from the lattice

The reference is [Short Distance, (4), (9) and (31)](../overlap_adjoint_20261205/overlap_schedule_short_distance_dec26.md). We treat the six spin singlets and the 24 curvature-spin singlets at weights $3$ and $7/2$. This is the part of the field count that is needed for the 26 independent indices of the target. We give a finite matrix argument in place of compactness of a moving subspace. There is no result here for arbitrary higher jets.

Fix the same $p,N,c,\beta,Z,\mathrm{mix},\mathrm{ref}$ throughout. Take an `IsBare` presentation $X,\iota$, a cutoff limit $S$ along $\phi$, and then a period limit $W$ along $\psi$ with periods tending to infinity. Use `IsCutoff`, strict increase of $\phi$ and `NullReference`. All readings refer to the original expectation with these inputs. The operator order is the order written in the word. No interchange of two odd slots is implicit.

Here is the precise additional comparison [`short`](TargetFree/ShortDistance.lean). It is an **input**.

1. Fix a nonzero spin normalization $\sigma$ and $d>0$. Take any six nonnegative smooth compact profiles of integral one inside the closed balls of radius $d$ at times $1,2,3$ and $0,-1,-2$ on the time axis. Require strict time order across the two groups.
2. Given $\epsilon>0$, choose a common centre $z$, scale $t>0$, 90 left polynomials $u$ and a single $30\times30$ matrix $A$. The actual profiles are $f((x-z)/t)$ as in [Zoom](TargetFree/Zoom.lean). There is no implicit power of $t$ in this convention. The right list is the column list below multiplied by $A$, repeated for each right profile.
3. For arbitrarily large period indices $i$, for arbitrarily large cutoff indices $n$ at that $i$, choose two scalar vectors $a,b$. The matrix of [corrected readings](TargetFree/Rebase.lean) must be within $\epsilon$ in each entry of the free smeared matrix for the original profiles. All entries use the **same** $(\psi(i),\phi(n))$, the same weights and the same two vectors. No boundedness or convergence of $a,b$ is required.

[`two_point`](TargetFree/ShortDistance.lean) obtains one right profile and 26 distinct left rows. Their **unsubtracted** two-point determinant on the target has modulus bounded below by one fixed positive number at nested cofinal indices. Moreover, at this right profile the 90 connected tests on a target combination are zero exactly when all its 26 coefficients are zero. Thus no nonzero such combination is a scalar beside all separated fields. By [the exact determinant criterion](../target_label_motion_20270101/PROOF.md), this suffices for faithfulness on the labelled subspace of the measured quotient.

## Free calculation

Write $C_2$ for the second compound in increasing-pair order. At $x\ne0$ let $r^2=x\cdot x$, $P=xx^t/r^2$, $R=I-2P$ and $g=4/(4\pi^2)$. [Green](TargetFree/Green.lean) differentiates $g/r^2$ in the two arguments. The mixed matrix is $2g(I-4P)/r^4$. Antisymmetrizing the two curls gives

$$
K(x) = \frac{4g}{r^4} C_2(R).
$$

In the expansion of $C_2(R)$ the terms quadratic in $P$ cancel by rank one. Since $R^2=I$, multiplicativity of $C_2$ gives invertibility. [Spin](TargetFree/Spin.lean) uses the paper's gamma matrices, including the phase in `slash`, and
$S(x)=(\sigma/r^4)\,\mathrm{slash}(x)(-\mathrm{chargeConj})$.
The Clifford identity and charge matrix give invertibility of $S$.

[Wick](TargetFree/Wick.lean) starts from the two signed cross-contractions of the ordered spin pair and the single curvature-spin cross-contraction, with equal-colour covariances. Summing over both colour indices gives the block matrix

$$
K_0(x)=\operatorname{diag}\big(-3C_2(S(x)),\,3K(x)\otimes S(x)\big).
$$

The off-diagonal parity blocks vanish in this definition. [`point_unit`](TargetFree/Maxwell.lean) proves the displayed kernel invertible at every nonzero displacement. This calculation concerns the specified contractions. Matching the physical propagator convention and comparison with the actual interacting fields remain part of the input.

At left time $1+i$ and right time $-j$, for $0\le i,j<3$, the lag is $1+i+j$. The blocks of $K_0$ on the positive ray are homogeneous of orders $-6$ and $-7$. After a common permutation the whole matrix is block diagonal. Each diagonal block is the Kronecker product of the corresponding unit-time matrix and the time matrix with entries $(1+i+j)^{-p}$ in the matching order. [ThreeTimes](TargetFree/ThreeTimes.lean) checks the two three-by-three determinants by rational arithmetic. [Hankel](TargetFree/Hankel.lean) concludes that the matrix of size 90 is invertible.

[Profiles](TargetFree/Profiles.lean) constructs shrinking nonnegative profiles with mass one. Each product has mass one on the product space. Given any entry and a tolerance, continuity in a neighbourhood of the pair of distinct centres makes the oscillation on the product support smaller than the tolerance once the radii are small. Integrating against the product controls the difference of the entry from the point reading. Compact support and strict separation suffice for the integral. [SixTests](TargetFree/SixTests.lean) takes a common index for all entries and uses continuity of the determinant. In particular the profiles exist for **every** prescribed $d>0$. No field is evaluated on a delta function.

## The low columns

[SpinPairs](TargetFree/SpinPairs.lean) constructs all six ordered colour sums as actual bare polynomials. At the insertion site the link displacement is zero. [Chiral](TargetFree/Chiral.lean) applies the concrete charge matrices and Grassmann signs. The two lattice bilinears in their given order are

$$
2X_0\cdot X_1-6\mathbf1,\qquad -2X_2\cdot X_3-6\mathbf1 .
$$

In [Embedding](TargetFree/Embedding.lean) the two corresponding **reference** columns use $\mathrm{ref}(e_+)/2$ and $-\mathrm{ref}(e_-)/2$. The four other spin pairs use the bare polynomials. All 24 oriented strength columns use their reference images. Thus there is an injection `place` from the 26 target indices into this list $V$, and $\mathrm{ref}(e_l)=d_l V_{\mathrm{place}(l)}$ with $d_l=2,-2,1$ as appropriate. This exact identity does not identify an unfitted field with its fitted reference. In the interacting calculation `NullReference` identifies the target and the reference **in the separated limit readings**.

## Removing the shifts and the change of coordinates

Let $P$ denote the raw pair matrix for the chosen fields and let $l,r$ denote their one-point columns. Write

$$
C=P-lr^t,\qquad D=P-ar^t-lb^t+ab^t
   = C+(l-a)(r-b)^t .
$$

These are bilinear products, with no conjugation. [Readings](TargetFree/Readings.lean) and [Covariance](TargetFree/Covariance.lean) use ordered convergence of the fixed readings to obtain convergence of $C$. Once tests, scale, $u$ and $A$ have been fixed, the finitely many entries have a common eventual set. First choose $\epsilon$ inside the invertibility neighbourhood of the free matrix. Choose a single finite index from the frequent comparisons of accuracy $\epsilon/2$ at which $C$ is also within $\epsilon/2$ of its limit. Keep the outer product at this index. Its factors can be written as $l_\infty-a',r_\infty-b'$ by defining new shifts at the limit. This gives an invertible corrected matrix at the limit, even when the earlier shifts diverge. [Rebase](TargetFree/Rebase.lean) proves this with the period filter outside the cutoff filter. Entrywise frequent comparisons with unrelated shifts would not justify choosing the common index.

In the limit $D=P+UV$ where $U=[l,a]$ and $V$ has rows $-b^t,(b-r)^t$. Partition the columns into three disjoint blocks of 30. At least one block $j$ has the property

$$
P_j v\in\mathrm{im}\,U\quad\Longrightarrow\quad v=0.
$$

Otherwise extend a nonzero witness from each block by zero on the other blocks. These three vectors are linearly independent. Their images under $D$ lie in the space spanned by two columns, contrary to injectivity. This is [BlockLoss](TargetFree/BlockLoss.lean), in a form allowing any number of blocks greater than the number of error columns. Since $l$ is in the same space, the **same** block works both for $P_j$ and $C_j$.

[Rectangle](TargetFree/Rectangle.lean) removes the square coordinate change. The rectangular reading has the form $M A$, by linearity in the measured slot. Its injectivity implies injectivity and hence invertibility of $A$, then injectivity of $M$. Apply this to the raw and connected readings. Restrict to the 26 columns above and multiply by their nonzero factors. The connected conclusion gives the scalar test. From the raw conclusion select 26 linearly independent rows. The finite determinant criterion now applies to the original target words. [OnlyPairs](TargetFree/OnlyPairs.lean) performs both operations together.

Two separate variants explain the scope. In the single-group version [`get_panel`](TargetFree/Comparison.lean), invertibility of the **connected** sheet allows one singleton row among the candidates for a minor. The three-group result needs only raw pairs in the selected minor. [BothSides](TargetFree/BothSides.lean) also treats a target in the first slot when the left list has the prescribed repeated-column form. It takes the transpose of a matrix of numbers and keeps the order of every word. The general left list allowed by `short` need not have that form.

## How the article estimate enters

[`of_nine`](TargetFree/Nine.lean) accepts the following specialized input on the limit $W$. For each six-profile choice use common sequences $x_q\to+\infty$, centres $z_q$, scales $t_q>0$ and $u_q,A_q,a_q,b_q$. For each fixed entry $(i,j)$ allow its own constant $C_{ij}$ and starting index, with

$$
\big|(D_q)_{ij}-(K_{\rm smear})_{ij}\big|
\le C_{ij}\exp\big(-(1+\log\log x_q)^4\big).
$$

[Prices](TargetFree/Prices.lean) chooses one interior index for all entries. The scale is now fixed, so ordered raw convergence supplies `seen` for the same field choices. A small-profile norm restriction in a source estimate can be handled for these fixed shapes by multiplying each shape by a fixed nonzero constant and undoing the factors in a bilinear estimate, provided the subtractions are scaled with the slots. One must still check the normalization, domain of the estimate, common indices and field identification on the actual schedule. In particular the spectator polynomials, the common right matrix, and the two shifts in this formula must realize the corrected products from (4) and (9). The code proves the consequence of the displayed comparison, not its interacting estimate.

Finally [`at_energy`](TargetFree/Application.lean) uses the scheduled energy lemma from the previous packet. It keeps the cofinal upper cap. When the energy goes to zero, the comparison supplies the panel and one right inverse of the measured quotient carrying the remaining laws suffices. The rotation, star, reference shear and dynamical identities are used at this last application only. The argument does not assume `LimitData` to obtain the comparison, and proves neither the other physical estimates nor the full short-distance interaction law.
