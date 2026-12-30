# A sufficient single-field moment estimate for strong locality

[Continuum §4](continuum.md#4-strong-locality-as-a-moment-problem) reduces
a condition on the registered ambient net to a range condition. Here
is an independent sufficient test for that range. It concerns one
compactly smeared field at a time.

## Statement

Fix a parity component $A$ of a compactly smeared label with its
allowed scalar multiple of the identity. Write $A^\sharp$ for the
adjoint on the smooth core, $Q=A^\sharp A$ and $D=1+Q$. For every
compact polynomial vector $x$ assume there is a constant $C\ge1$
such that

$$
 \operatorname{Re}\langle x,Q^{2n}x\rangle
 \le C^{4n}(4n)!,\qquad n\ge1.
$$

This is `WordRange.Alternating`. One constant is used across the orders
of the word for the fixed $x$ and $A$. Neither uniformity over
spectators nor a joint bound involving a second field is required.
It is a sufficient input for the bounded graded commutation of all
entries of the graph projections, hence for the local ambient net.
The estimate itself remains to be proved for the physical fields.

This is a Stieltjes moment argument. We give the evidence in detail
because inferring strong commutation directly from commutation on a
common invariant core would leave a gap.

## From words to a positive operator

For every $k\le n$ the factorial estimate, symmetry and $m!\le m^m$
give

$$
 \|Q^k x\|^2 \le (4 B n)^{4n},\qquad
 B=\max(C,\|x\|),\quad n\ge 1.
$$

For $k=0$ this uses $B\ge1$. Successive insertion of the identity
costs at most $2^n$ by the triangle inequality. Thus
$\|D^n x\|\le (8 B n)^{2n}$. The remaining argument needs only
$\|D^n x\|\le (C' n)^{2n}$ for all sufficiently large $n$.
See [Alternating](SectorGap/Alternating.lean).

## An elementary defect argument on the initial domain

Take an inner product space $E$, possibly incomplete, a symmetric
endomorphism $D$ of $E$ with $\operatorname{Re}\langle y,Dy\rangle
\ge\|y\|^2$ and a continuous linear functional $f$ on $E$ such that

$$
 f(D^{n+1}x)=0\quad(n\ge0),\qquad f(x)\ne0 .
$$

Denote by $V_n$ the span of $x,\ldots,D^{n-1}x$ and $V_0=\{0\}$.
Let $u_n\in V_n$ represent $f$ there. These spaces are finite
dimensional, so no completion of the domain is needed. Set

$$
 d_n=u_{n+1}-u_n,\quad
 s_n=\operatorname{Re}\langle u_{n+1},D u_{n+1}\rangle,\quad
 r_n=|\langle d_n,D^n x\rangle|.
$$

We have $\|u_n\|\le\|f\|$, $d_n\perp V_n$ and
$\sum_{j<n}\|d_j\|^2=\|u_n\|^2$. Also $s_n>0$ since
$\langle u_{n+1},x\rangle=f(x)$.
See [Krylov](SectorGap/Krylov.lean).

For $m>n$, $Du_{n+1}$ belongs to $V_{m+1}$ and $f(Du_{n+1})=0$.
Consequently the $u_{n+1}$ are pairwise orthogonal for the form of
$D$. Write $T=\sum_{j<n}1/s_j$ and $w=\sum_{j<n}u_{j+1}/s_j$.
Then $\|w\|^2\le T$ and $\langle w,x\rangle=T f(x)$. This gives
the second bound

$$
 \sum_{j<n}s_j^{-1} \le \|x\|^2 / |f(x)|^2.
$$

See [DefectBound](SectorGap/DefectBound.lean). This is where the
positivity of the denominator controls the two-letter growth rate.

Write $u_{n+1}=y+tD^n x$ with $y\in V_n$. Pairing first with $d_n$
and then applying $D$ and pairing with $u_{n+1}$ gives

$$
 \|d_n\|^2=t\langle d_n,D^n x\rangle,\qquad
 \langle u_{n+1},D u_{n+1}\rangle=-t\langle d_{n+1},D^{n+1}x\rangle .
$$

No division by a Gram determinant is needed, even if some powers are
linearly dependent. In particular

$$
 s_n r_n\le\|d_n\|^2r_{n+1},\qquad
 r_n\le a_n^2r_{n+1},\quad a_n=s_n^{-1}+\|d_n\|^2.
$$

All $r_n$ are positive by $r_0=|f(x)|>0$ and the recurrence, and
$\sum a_n<\infty$. Yet $r_n\le 2\|f\| (C'n)^{2n}$ eventually.

Choose $m$ so the tail of $\sum a_j$ from $m$ is bounded by
$1/(4 C')$. Applied to $4 C'n a_{m+j}$ for $j<n$, the arithmetic
and geometric mean inequality gives

$$
 (2 C'n)^n\prod_{j<n}a_{m+j}\le 2^{-n}.
$$

For sufficiently large $n\ge m$, iteration implies
$r_m\le2\|f\|(2 C'n)^{2m}4^{-n}$, a contradiction.
Thus $f$ vanishes on $x$. See
[DefectGrowth](SectorGap/DefectGrowth.lean) and
[Stieltjes](SectorGap/Stieltjes.lean).

## Why the single-field statement suffices

For two spacelike smearings the two positive denominators $D_1,D_2$
commute on the smooth core by the local polynomial law. Each preserves
compact polynomial vectors. Suppose a Hilbert vector annihilates the
range of $D_1D_2$ on the core by inner product. For a fixed compact
polynomial $x$ and $n\ge0$ apply the preceding result to $D_1$ on
$D_2^{n+1}x$. Every positive $D_1$ power there lies in the joint
range. The vector therefore annihilates $D_2^{n+1}x$ for every $n$.
Apply the result to $D_2$ on $x$. Density of compact polynomials
now gives zero. This proves density of the range of $D_1D_2$ on
the full Hilbert space.

[OneLetter](SectorGap/OneLetter.lean) gives this last step in any
Hilbert space. [FieldPowers](SectorGap/FieldPowers.lean) identifies
the operators from the actual algebra, proves preservation by adjoining
a compactly supported letter, and uses the physical field bound for
the approximation in energy norms. `Measured.ready` accepts either the
three-moment approximation criterion or the factorial test together
with the other registered readings. Neither choice enters the direct
circle proof.
