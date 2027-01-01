# From the finite overlap to the two chiral readings

[Verification](VERIFY.md) · [Massless inverse](FERMIGRID.md) · [Actual extrema](OPTIMUM.md) · [Constrained response](SCORE.md) · [Clover](CLOVERTREE.md) · [Channel](CHANNEL.md) · [Construction](CONSTRUCTION.md)

The following results in `ChargeLimit.Dispersion` hold for the
operator `Paper.overlap` at the trivial field. They fix the
normalization of the spin term of the **actual one-letter tree
response**. The final identity uses the same test for both equations.

## Finite formula and bounds

Let $z_i$ be the eigenvalues of the four flat hopping operators on
a common nonzero vector. Write $d_i=1-\Re z_i$, $d=\sum d_i$,
$m=-1+d$, $s_i=\Im z_i$ and $r=\sqrt{m^2+\sum s_i^2}$. Then
[unitarity](ChargeLimit/ModeRadius.lean) gives

\[
 r^2=1+d^2-\sum_i d_i^2,\qquad 1\le r\le1+d,\qquad r-1\le d^2/2 .
\]

[The square of the Hermitian Wilson matrix](ChargeLimit/ModeSquare.lean)
on this vector is $r^2$. Applying `Paper.sign_mulVec` in the pinned
functional calculus gives [`Joint.action`](ChargeLimit/ModeSymbol.lean).
On the mode, $2D$ is the spin matrix

\[
 B(z)=b\,1+i\sum_j v_j\gamma_j,\qquad b=1+m/r,\quad v=s/r.
\]

The [scalar bounds](ChargeLimit/ModeScalar.lean) are
$d/(1+d)\le b\le 2d$ and $b^2+\sum_j v_j^2=2b$.
For $z_j=\exp(i p_j)$ and $Q=\sum_j p_j^2$ the
[uniform estimates](ChargeLimit/ModeBounds.lean) give $0\le b\le Q$
and, throughout $|p_j|\le\pi$, also $b\ge 2Q/(9\pi^2)$. For all
real momenta,

\[
 |v_i-\sin p_i|\le |p_i|Q^2/8,\qquad
 |v_i-p_i|\le |p_i|Q^2/8+|p_i|^3/6 .
\]

This controls the error in the odd part against the centered
difference even when the even part of the matrix has size $O(Q)$.

## Taking the limit on allowed modes

For arbitrary seam $c$ the wave is
$\prod_i z_i^{[x_i-c_i-1]_N}$, where the exponent is the nonnegative
residue. When $z_i^N=-1$ it is an [exact signed shift eigenvector](ChargeLimit/ModeSeam.lean)
even for $N=1$. Multiplying by [any spin and color amplitude](ChargeLimit/ModePlane.lean)
gives the claimed finite formula. The amplitude is recovered at
$c+1$, where the wave is one.

Fix any four integer labels $\ell$. [`antiperiodic`](ChargeLimit/ModePhase.lean)
constructs the allowed phases with angles $p=P/N$ and
$P_i=(2\ell_i+1)\pi$. Let $O_N$ have as column $j$ the color-zero
output at $c+1$ of the actual $D$ on the wave with spin basis vector
$j$ in each color. The [coefficient derivatives](ChargeLimit/ModeSpeed.lean)
and [`observed_eq`, `measured`](ChargeLimit/ModeLimit.lean) give

\[
 2 O_N=B(e^{iP/N}),\qquad
 \lim_{N\to\infty}N O_N=\tfrac i2\sum_j P_j\gamma_j .
\]

The cut may vary arbitrarily with $N$. This is a fixed-mode
statement. No density of a chosen family of modes or interchange
of a limit with a propagator sum is required.

## The same test on the signed response

At a site $x$, let $u$ be the wave divided by its value at $x$,
supported in one input spin and color. The test on an ordered
Grassmann expression $Y$ is the [complex linear functional](ChargeLimit/ModeProbe.lean)
$\sum_p u_p\,\mathrm{body}(\partial_pY)$. There is no conjugation.
[`Anti.at_site`](ChargeLimit/ModeTest.lean) and [`Anti.spin`](ChargeLimit/ModeExtract.lean)
combine the factor 2 in $X=2\gamma(F)D\lambda$ with the half in $D$.
The extracted spin matrix is exactly $\gamma(F)B(z)$ where
$\gamma(F)=\tfrac12\sum_{ij}F_{ij}\gamma_i\gamma_j$.
For either output chirality $\chi$, the [opposite input projection](ChargeLimit/ModeChiral.lean)
removes the whole scalar part. The resulting matrix is
$P_\chi\gamma(F)i\sum_j v_j\gamma_j$.

Now take $F$ to be the [measured minimizing clover](CLOVERTREE.md)
in the chosen color and $g=z_\beta PJ$ the original
[linearized site force](SCORE.md) in that color. [`alternating`](ChargeLimit/ModeColor.lean)
checks the skew identity for this very $F$. To put both matrices on
one [centered product test](ChargeLimit/ModeFixture.lean), take the
two affine factors with values one and slopes $0,iv$, respectively,
and the quadratic potential with curvature $F$ and Hessian
$H_{ij k}=\delta_{ij}g_k/3$. Its curl has divergence exactly $g$.

For link and spin weights $\eta,\xi$, at **any nonzero test step**
the [projected symbol](ChargeLimit/ModeWard.lean) and
[`Dispersion.equations`](ChargeLimit/ModeResponse.lean) identify the
path derivative of the projected, measured response with

\[
 2\eta\,\mathrm{bare}(\mathrm{gauge})-
 \xi\,\mathrm{bare}(\mathrm{fermion}) .
\]

Here `bare` is evaluated on the common test above. The response is
scaled by $4/\beta$ with the separately identified form variation
subtracted as in [`Tree.equations`](SCORE.md). The familiar quarter
in the spin term belongs to replacing $F$ by the centered coarse
curvature. It is not a second factor from $D$. The polynomial test
represents the specified one-site data. It does not identify the
original global link field with a quadratic polynomial, establish
independence of all five readings on realizable fields, or prove a
signed, interacting continuum comparison.
