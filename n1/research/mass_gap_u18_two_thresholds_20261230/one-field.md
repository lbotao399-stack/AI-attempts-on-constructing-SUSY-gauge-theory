# A sufficient single-field moment estimate for strong locality

[Continuum §4](continuum.md#4-strong-locality-as-a-moment-problem) reduces
a condition on the registered ambient net to a range condition. Here
is an independent sufficient test for that range. It concerns one
compactly smeared field at a time.

## Statement

Fix a parity component $A$ of a compactly smeared label with its
allowed scalar multiple of the identity. Write $A^\sharp$ for the
adjoint on the smooth core, $Q=A^\sharp A$ and $D=1+Q$. For
$x=\Omega$ alone take nonnegative weights $w_m$ with divergent
sum and a constant $K\ge0$. The required inequality, for all
sufficiently large $m$ and $n=2^m$, is

$$
 \operatorname{Re}\langle x,D^{2n}x\rangle\, w_m^{4n}
 \le K n^{4n}.
$$

This is [`WordRange.Vacuum`](SectorGap/VacField.lean) with
[`Defect.Read`](SectorGap/DyadMoment.lean). Each label, parity,
identity coefficient and test may have its own weights and constant.
One may omit orders by setting their weight to zero. No bounds for
other initial states or joint estimates involving two fields are
required. The estimate suffices for bounded graded commutation of
all entries of the graph projections, hence for the local ambient net.
It remains to be proved for the physical fields.

This is a Stieltjes moment argument. Commutation on a common
invariant core by itself would leave a gap.

## Two sufficient bounds and the vector estimate

One explicit choice is $w_m=1/(C(m+1))$ with $C>0$. It suffices
that the moment be at most $(C n(1+\log_2 n))^{4n}$ at these
orders. The [harmonic series](SectorGap/DyadLog.lean) is divergent.

A different sufficient condition is the usual alternating word bound

$$
 \operatorname{Re}\langle x,Q^{2k}x\rangle
 \le C^{4k}(4k)!,\qquad k\ge1,\quad C\ge1.
$$

For $0\le k\le n$, symmetry and $j!\le j^j$ give
$\|Q^k x\|^2 \le (4 B n)^{4n}$ with $B=\max(C,\|x\|)$ and $n\ge 1$.
Successive insertion of the identity costs at most $2^n$ by the
triangle inequality. Thus $\|D^n x\|\le (8 B n)^{2n}$.
This gives constant weights $1/(8B)$.
See [Alternating](SectorGap/Alternating.lean) and
[`factorial_vacuum`](SectorGap/VacField.lean).

In general, moving $n$ powers from right to left identifies the
moment with $\|D^n x\|^2$. After changing $K$ the condition is
equivalent to [`Sparse`](SectorGap/DyadLimit.lean),

$$
 \|D^n x\|\, w_m^{2n}\le K n^{2n},\qquad n=2^m
$$

for all sufficiently large $m$. This uses symmetry on the invariant
domain, without a self-adjoint extension.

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
$\sum a_n<\infty$. Also $r_n\le 2\|f\|\,\|D^n x\|$.
The [all-orders argument](SectorGap/Stieltjes.lean) is enough for
constant factorial growth. The following strengthening handles
nonconstant weights and gaps in the observations.

## A summable bound at powers of two

For $n=2^m$ put $B_m=\sum_{n\le i<2n} a_i$, $c_0=a_0$ and
$c_{m+1}=c_m/2+2B_m$. Telescoping gives

$$
 \sum_{j<m}c_j+2c_m\le4\sum_{i<2^m} a_i .
$$

In particular [the sequence $c$ is summable](SectorGap/DyadSum.lean).
We have $n^n\prod_{i<n}a_i\le c_m^n$. Indeed this is an equality
for $m=0$. The arithmetic and geometric mean inequality applied to
the next block of $n$ terms gives the [induction step](SectorGap/DyadProduct.lean)

$$
 (2n)^{2n}\prod_{i<2n} a_i \le (4 c_m B_m)^n \le c_{m+1}^{2n}.
$$

Iterating $r_i\le a_i^2 r_{i+1}$ from zero to $n$ and using the
vector estimate yields, eventually,

$$
 r_0\,w_m^{2n}\le 2\|f\| K c_m^{2n}.
$$

Consequently $w_m\le \max(1,2\|f\|K/r_0)c_m$ on a tail. This
contradicts divergence. Thus $f$ must vanish on $x$. See
[`cyclic_sparse`](SectorGap/DyadLimit.lean). No division by a
weight occurs.

## Transporting the vacuum estimate

Put $D=D(A)$. If $W$ is a field commuting with $D$ on the smooth
core and has formal adjoint $Z$ there, then

$$
 \|D^n W x\|^2
 =\operatorname{Re}\langle ZW x,D^{2n}x\rangle
 \le \|ZW x\|\,\|D^{2n}x\|.
$$

To check this, move the left $D^n$ to the other side, commute
$D^{2n}$ through $W$, then take the formal adjoint of $W$. Thus
the vector estimate on $x$ gives the same condition on $W x$
with weights $w_{m+1}/2$ and constant $1+\|ZWx\|K$. The shift
absorbs the doubling of the order and preserves divergence. The calculation works for $D(B)$ as
well as for a letter. It uses [no bound on the norm of an
unbounded operator](SectorGap/VacGrowth.lean).

Now take two spacelike separated compact smearings $A,B$, with
their two positive denominators $D_1,D_2$. These commute on the
smooth domain. They are both even. Consequently they commute with
each letter of a compact word $W$ whose supports are spacelike
to both original supports. This follows by adding the two parity
components, using the compact chart on the same Hilbert space.
[The field calculation](SectorGap/VacField.lean) includes the
identity coefficient in each name.

Suppose a Hilbert vector annihilates $D_1D_2$ of the smooth core.
From the vacuum estimate and repeated transport, each denominator
obeys the growth condition on $x=W\Omega$. In addition $D_1$
obeys it on every $D_2^{n+1}x$. Every positive $D_1$ power there
belongs to the joint range. The defect argument first shows that
the vector kills $D_2^{n+1}x$ for each $n$, and then, using $D_2$,
that it kills $x$. Only the algebraic commutation and adjoint laws
on the invariant domain have been used.

## Why distant words are sufficient

A fixed compact word has finitely many bounded supports. For all
translations $a$ in one open ball about a sufficiently large spatial
translation, its letters are spacelike to both original supports.
[VacFar](SectorGap/VacFar.lean) uses the quantitative spacelike ball
bound of `XuGap.apart_ray`. [VacTranslate](SectorGap/VacTranslate.lean)
uses translation covariance on each letter and the invariant vacuum.
It follows that $F(a)=\langle v,U(a)W\Omega\rangle$ vanishes on
that ball. The following argument brings the result back to zero
translation without any hypothesis of cyclicity for the observables
in a specified region.

Use the lower spatial momentum convention of the actual joint
calculus. For a future direction $b$ put
$q=b^0p_0+\langle\mathbf b,\mathbf p\rangle$. This is nonnegative
on the spectrum. Define $k=1+\max(0,q)$ and the bounded multiplier

$$
 G(z,p)=\frac{e^{i z k}}{i k},\qquad \operatorname{Im} z\ge0 .
$$

Its derivative and every difference quotient on this closed
half-plane have norm at most one. Hence the
[spectral integral](SectorGap/VacSpectrum.lean) on any Hilbert
vector has a derivative there, including on the boundary. Along
the real axis the derivative is $e^{it}U(tb)$. If $F(a+tb)=0$
near $t=0$, the scalar primitive for the translated vector is
constant on a real interval. [One-sided uniqueness](SectorGap/VacEdge.lean)
after subtracting that constant, followed by differentiation on
the boundary, gives $F(a+tb)=0$ for every real $t$.

Apply this along two directions. Choose a future time vector $b$
so large that $a+b$ is future too. Starting with an open set of
zeros near $a$, translating by $b$ gives an open set of zeros
near $a+b$. Moving by $-(a+b)$ gives $F(0)=0$. See
[VacOpen](SectorGap/VacOpen.lean). Each original compact word
is therefore annihilated. [Global cyclicity](SectorGap/VacDense.lean)
now implies $v=0$, proving density of the joint range. This
step uses only the positive-energy translation spectrum and has
no mass-gap premise.

`Measured.ready` accepts the three-moment approximation criterion
or this vacuum test, along with the other registered readings.
The earlier sufficient estimate on every compact polynomial state
implies the new one by the empty word. The new test removes those
other states from this assumption. Neither test is needed for the
direct physical-circle application.
