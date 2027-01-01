# One scalar for both signed chiral tables

[Guide](README.md) · [Local law](SIXFACES.md) · [Finite contraction and mixing](PLAQUETTES.md) · [Single channel](LOCALCOST.md) · [Verification](VERIFY.md)

Consider the twelve $F_{ij}\lambda_\alpha$ labels with $i<j$ and the two
spin components of a fixed chirality. Use the same scalar matrix
$Z=(\sqrt{\beta}/a^2)\,1$ on the **entire** field alphabet, including
the other chirality. No matrix inversion or measurement of a correlation
is needed to choose $Z$.

Let $a\to0$ through positive spacings and $\beta\to+\infty$. There exist
an article cutoff and periods with $Na\to\infty$, protected at every step
with nonzero denominators, and a single subsequence on which **both**
$12\times12$ signed pair tables converge to

\[
  (A\otimes J_s)\,\Delta,\qquad
  \Delta(f)=\int_{\mathbb R^4}f(y,y)\,dy,\qquad
  J_+=\begin{pmatrix}0&1\\-1&0\end{pmatrix},\quad J_-=-J_+.
\]

Here $A$ is one real symmetric strictly positive definite matrix of
order six. The two coefficient matrices are invertible, each with
determinant $(\det A)^2$. Convergence is uniform on bounded subsets of
the **joint** Schwartz space. All entries vanish on strictly time-ordered
tests already at every cutoff. These assertions use the literal
normalization by the four-cut massless vacuum.
See [`physical`](ChargeLimit/JointLaw/Actual.lean).

## Where strict positivity comes from

The bounds apply to any fixed article cutoff with $V=N^4$, $N\ge2$,
$\beta$ sufficiently large and $\log\beta\le RV$ for fixed $R\ge0$.
At any fine site write $F_p$ for the three real Pauli components of
the $p$th forward face. For every real $w\in\mathbb R^6$ and every
$v\in\mathbb R^3$,

\[
   l\sum_p w_p^2 \le
   \beta\mathbb E_0\left\|\sum_p w_p F_p-v\right\|^2.
\]

For each $p$ with $w_p\ne0$, the error divided by $w_p^2$ is the squared
error of a [predictor from the other five faces](SIXFACES.md).
The resulting six lower bounds [add](ChargeLimit/JointLaw/Coercive.lean).
For $v=0$ Cauchy–Schwarz and the one-face upper bound give the reverse
inequality with a constant $u$. Thus for the six-by-six second moment
$H_{pq}=\mathbb E_0 F_p\cdot F_q$ one has

\[
       0<l\,1\le\beta H\le u\,1 .
\]

See [`spectral`](ChargeLimit/JointLaw/Quadratic.lean). For the
[retained plaquettes](REDUCTION.md) the block is site independent,
and the [full Gram matrix](ChargeLimit/JointLaw/Lattice.lean)
$G$ has these blocks and zero intersite entries by definition.
All [eigenvalues](ChargeLimit/JointLaw/Eigenvalue.lean) of $\beta G$
lie in $[l,u]$. This part requires no mod-four window.

## Passing to the distributions

On the index window, the actual signed pair expectation before field
mixing is $B_s=G\otimes J_s$. In particular the finite-volume
[determinant bounds](ChargeLimit/JointLaw/Determinant.lean) are

\[
 l^{6V}\le\det(\beta G)\le u^{6V},\qquad
 l^{12V}\le|\det(\beta B_s)|\le u^{12V}.
\]

For $Z$ as above the [literal joint correlation](ChargeLimit/JointLaw/Family.lean)
is $(\beta H\otimes J_s)\,a^4\sum_x f(p_x,p_x)$. Along **any**
[scaling path](ChargeLimit/Plaquettes/Rate.lean) with the index window
and growth bound eventually, the six-by-six amplitudes are
[precompact](ChargeLimit/JointLaw/Compact.lean). The inequalities survive
every convergent subsequence and the [diagonal Riemann sums](DIAGONAL.md)
converge strongly. [`strong` and `simultaneous`](ChargeLimit/JointLaw/Limit.lean)
give the conclusion for these paths. For the existence assertion above
[`supply`](ChargeLimit/Plaquettes/Supply.lean) arranges suitable periods.

The result gives no uniqueness of $A$, mixed-chirality limit, higher
Schwinger functions or separated signal. In particular the invertibility
of a contact coefficient does not establish the target short-distance
law at distinct points or any reconstruction axiom.
