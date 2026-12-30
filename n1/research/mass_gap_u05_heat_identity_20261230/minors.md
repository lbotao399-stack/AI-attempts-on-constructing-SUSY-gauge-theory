# A bound proportional to the remaining number of pairs

Let $V_M(w)$ be the ordered Berezin coefficient for a word of
$k$ basis slots out of $N$. For complex skew matrices $M,D$
with Euclidean operator norms at most one,

$$
|V_M(w)|\le1,\qquad
|V_M(w)-V_D(w)|\le
\left\lfloor\frac{(N-k)_+}{2}\right\rfloor\|M-D\| .
$$

[The first bound](MinorBound.lean) and [the difference](SharpMinors.lean)
allow singular matrices and repeated slots. The linear constant is
sharp in general. For the empty word and $p$ independent, equally
scaled oriented skew pairs the coefficient is $t^p$, with derivative
$p$ at one.

## Keeping the last row under control

A sum of absolute values in the contact recursion can give a
factor growing with dimension for **each** remaining pair. Instead
pick a missing slot $b$ and keep the final row $X_{b\cdot}$ as a
single argument $E(M,X)$ after $w,b$. Then
$E(M,M)=V_M(w)$, and $E$ is linear in $X$.

By [complex two-coordinate rotations](Eliminate.lean), choose a
unitary $T$ fixing the occupied source coordinates and $b$ so that
$(XT)_{b\cdot}$ has at most one nonzero entry on the free slots.
[The congruence](FinalPair.lean) changes $E(M,X)$ to
$E(T^T M T, XT)$ with a factor $\det T$ of modulus one.
Contributions from occupied coordinates vanish by alternation.
The surviving entry has magnitude at most $\|X\|$. This proves
the first estimate inductively. For the difference use

$$
 E(M,M)-E(D,D)=E(M,M-D)+E(M,D)-E(D,D).
$$

The first term costs at most $\|M-D\|$. Use a common rotation for
the last two terms, then induct on two more source slots. The
operator norm of the matrix difference is unchanged. The full
and excessive degree cases require no matrix bound. The one-slot
deficit vanishes by parity.

## Back to the actual link integral

[Skew projection](ProjectSkew.lean) leaves the ordered coefficients
unchanged and is contractive. Multiplication by the charge matrix
and the slot enumeration preserve the norm, giving the same
[monomial estimates](Monomial.lean) for the uncharged operators.
On the support of `gaugeDensity` the Wilson spectral gap gives

$$
\|mI+(1-m)D_u-D_{\rm sharp,m}\|\le |1-m|e^{-u}\qquad (u\ge0).
$$

[Both are contractions](MassContraction.lean) for $|m|\le1$.
Writing $P(U)=\sum_w p_w(U)w$, define

$$
 B_\beta(P)=\int dU\,w_\beta(U)\sum_w
     |p_w(U)|\left\lfloor\frac{(12n^4-|w|)_+}{2}\right\rfloor .
$$

For `Good` polynomials the union of word supports is finite at
fixed lattice and the coefficients are continuous. The
[integrated error](Budget.lean) is at most
$B_\beta(P)|1-m|e^{-u}$. For the vacuum the coefficient multiplier
inside this integral is simply $6n^4$.

For $-1\le m<1$ the soft reading equals the [adjusted heat
reading divided by the scalar](Corrected.lean) at every field.
The [normalized limit](NormalizedLimit.lean) uses convergence of
the two integrals and a nonzero sharp denominator. No lower bound
independent of cutoff follows from the fixed-lattice argument.
The [path comparison](comparison.md) keeps the field-dependent
multiplier when invoking reflection positivity.
