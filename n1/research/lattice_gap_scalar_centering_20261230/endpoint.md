# Why the third-derivative threshold is strict

Here the hypothesis being tested is the one-root unit-ball estimate of
[the proof](proof.md), with no assumptions about how an interacting array
is generated. We exhibit a finite periodic density, including its sign
and normalization. The example only limits what the unit-ball estimate
can prove.

## 1. A signed root with no constant part

Fix a box with $3\mid L$, for instance an allowed odd power of three.
Let $0<\gamma<1$, $\varepsilon=\gamma-1/10$ and $C_\varepsilon=1$.
The example at $\gamma=1/10$ uses $\varepsilon=0$ and hence satisfies
the bound with every positive epsilon loss as well.
For $t<N$ use the root

$$
 T_t(g)=A_t\,\frac{\rho_t}{a_t}
 \left(g(0)-L^{-4}\sum_{r\in G_L}g(a_{t+1}r)\right).
$$

Every point used is a fine offset, including at $t=N-1$.
In the maximum norm all offsets are within $a_t$ of zero. Consequently
$\|T_t(g)\|\le A_t$ on unit tests. The constant part vanishes exactly.
For an $a_t$-periodic profile we can just as well choose centered
representatives of these residues.

The explicit coefficients $c_t(r)$ at fine spacing $b$ are obtained by
multiplying the coordinate readings of $T_t$ by $b^{-4}$. The embedding
of a child $r$ into $G_{m_t}$ is $r\mapsto m_{t+1}r$.
That finite subset is stable under $r_i\mapsto-r_i\bmod m_t$ in each
axis. The root difference has the identity reflection action as an even
real scalar. It is also invariant under permutations of the axes.
[Children](ScalarCentering/Children.lean) proves the norm estimate,
[Coefficients](ScalarCentering/Coefficients.lean) constructs the density,
and [EvenExample](ScalarCentering/EvenExample.lean) proves its coordinate
reflection symmetry.

Write $S_t(f)=F_t(0)$. The finite centering identity, now between two
adjacent levels, gives $L^{-4}\sum_{r\in G_L} F_t(a_{t+1}r)=S_{t+1}(f)$.
Thus

$$
 U_t(f)=0,\qquad
 R_t(f)=A_t\rho_t a_t^{-5}\big(S_t(f)-S_{t+1}(f)\big).
$$

## 2. The mode selected at level $t$

Take the first axis and put

$$
 w_j=a_j^3L^{-\gamma j},\qquad
 f_N(x)=\sum_{0\le j<N} w_j\cos(2\pi x_1/a_j).
$$

Use this same $f_N$ at every level. A mode with $j\ge t$ is identically
one on the level-$t$ grid before multiplying by its weight. If $j<t$,
the translations by $\pm a_j/3$ along the first axis permute that grid.
The sum of the two translates of the mode is its negative. Thus its grid
sum vanishes. Each surviving unit mode contributes $d^4$ including the
cell volume. In particular

$$
 S_t(f_N)-S_{t+1}(f_N)=d^4 w_t,\qquad
 R_t(f_N)=\frac{d^4}{h^2}L^{(1/10+\varepsilon-\gamma)t}.
$$

The last exponent is zero. In the sign convention of (19a)

$$
 D_s(f_N)=-(N-s)d^4/h^2.                                      \tag{6}
$$

This is exact for $s\le N$. See [Selector](ScalarCentering/Selector.lean),
[Blocks](ScalarCentering/Blocks.lean), [Endpoint](ScalarCentering/Endpoint.lean)
and [Obstruction](ScalarCentering/Obstruction.lean). For any
$0<\gamma<1/10$ with $\varepsilon=0$, the same formula for $R_t$ gives
exponential growth.

## 3. Uniform regularity

Write $q=L^{-\gamma}$, so $0<q<1<Lq$. Each derivative of order $r\le3$
of the $j$th weighted mode has supremum bounded by
$(2\pi)^r a_j^{3-r}q^j$. The third derivative on the active axis is
$(2\pi)^3q^j\sin(2\pi x_1/a_j)$. At a separation $0<z\le1$ its
increment is bounded by both $B q^j$ and $D z(Lq)^j$ with
$B=2(2\pi)^3$, $D=(2\pi)^4/h$. Pick $k$ with $L^{-k}<z\le L^{1-k}$.
Then $zL^k\le L$ and $q^k\le z^\gamma$. Use the second estimate for
$j<k$ and the first for $j\ge k$. The sum, with any truncation, is at most

$$
 \left(\frac{DL}{Lq-1}+\frac{B}{1-q}\right)z^\gamma.
$$

All mixed derivatives and all derivatives in the other directions
vanish. With the same constants we have a bounded family in
$C^{3,\gamma}$, including the stated pure derivative conditions.
[Split](ScalarCentering/Split.lean), [Derivatives](ScalarCentering/Derivatives.lean)
and [HolderEstimate](ScalarCentering/HolderEstimate.lean) prove the
oscillation estimate. [Counterprofile](ScalarCentering/Counterprofile.lean)
and [Sharpness](ScalarCentering/Sharpness.lean) give the hypotheses used
in (5) and an arbitrarily large violation of a uniform bound at equality.
The Lean theorem takes the window to be the whole fixed box and permits
the test to depend on the chosen cutoff.

## 4. Fixed test inside a cell (written extension)

The series with all $j\ge0$ defines a single periodic $f\in C^{3,\gamma}$.
Indeed the series for the derivatives through order three converge
uniformly by the same summable estimates, and the third derivative
increment bound passes to the limit. At any given cutoff the discarded
modes $j\ge N$ are constant on the entire fine grid. The probes kill this
constant, so (6) holds for $f$ as well.

For localization take $d=1$, an allowed $h$, $\ell=1/2$ and a fixed
$0<\delta_0<1/2$. Choose $s$ sufficiently large that $\ell/a_s$ is an
integer and $a_s<(1-2\delta_0)\ell$. The interiors at distance
$>\delta_0\ell$ from the faces of **all** translates of a cell by
level-$s$ lattice steps cover the torus. Start with faces on level-$s$
link planes, so every such translate also has link-plane faces. To see
the cover, take the nearest allowable cell center separately on each
axis. The displacement has maximum norm at most $a_s/2$.
Use a finite smooth partition of unity subordinate to this cover,
for example smaller nonnegative smooth bumps covering the torus
divided by their sum. Each product of $f$ with one partition function
has support away from the cell faces and the same regularity, with
constants depending on this fixed cover. Such a product can be read
on a single Euclidean chart and extended by zero.

The arrays, $s$ and $N$ are common to all products. By linearity and (6)
at least one fixed product has unbounded comparison along a subsequence
of cutoffs, of magnitude at least $(N-s)d^4/h^2$ divided by the number
of products. Scaling that product by a fixed positive constant can impose
a unit regularity bound. This uses only translation of the allowed
cell positions, with the arrays left fixed. The construction does not
satisfy a uniform five-derivative bound and says nothing about additional
cancellation in a scalar generated by the interacting theory.
