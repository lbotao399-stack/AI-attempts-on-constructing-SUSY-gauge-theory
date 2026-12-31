# Which radial differences must vanish

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · U1.U11 and U1.U18 · adjoint overlap

The additional [continuum application](continuum.md) compares the
Wilson-table value with the measured radial average modulo the image
of the acting charge. It originally asks for an explicit correction.
[ProjectedReadings](SectorGap/ProjectedReadings.lean) removes that search
from the hypotheses. The chart, spectator tests, tensor window,
covariance, collision error and surface bounds remain unchanged.

## A finite comparison

Write $q:V\to V$ for the action on the algebraic labels and
$A(t),B(t)$ for two finite radial sums with $m,n$ labels.
Choose a linear $s$ with $qsq=q$ by splitting onto the range and
extending the splitting. Then $R=1-qs$ has kernel precisely
$\operatorname{im}q$. No inverse of $q$ on the full label space
or Hilbert-space projection is assumed. [ExactModes](SectorGap/ExactModes.lean)
selects at most $m+n$ separating spectators on the span of the
projected labels in $R(A-B)$. The spectators are fixed before the
limit in $t$.

The following conditions are equivalent.

* For every linear extension $L$ of ordinary scalar limits, the
  finite-part difference $A_L-B_L$ belongs to $\operatorname{im}q$.
* For every linear functional $\ell$ annihilating that image,
  $\ell(A(t)-B(t))\to0$ as $t\to\infty$.
* For each of the chosen spectators $P_i$,
  $P_i(R(A(t)-B(t)))\to0$.

Indeed, for a nonconvergent scalar function, separate its
class modulo the convergent functions by a nonzero linear functional.
Adding a multiple of that functional to one extension prescribes
any desired finite part. Hence unanimity of all extensions at a
scalar is equivalent to ordinary convergence to that scalar.
[FinitePartTest](SectorGap/FinitePartTest.lean) proves this fact.
Apply it to the projected readings and use separation on the
finite span. The dual version follows by separation on the quotient
by $\operatorname{im}q$. No boundedness of these algebraic extensions
is needed.

[ResidualTests](SectorGap/ResidualTests.lean) now takes $s(A-B)$ as
the correction. It keeps both old lists of radial functions. For
every $L$ this one correction maps to $A_L-B_L$, so its residual
passes **all** spectator limits. [ProjectedMatch](SectorGap/ProjectedMatch.lean)
uses eventual agreement of the word expansion with the actual
average, then constructs the full comparison. The truth of the test
is independent of the chosen splitting and sufficient separating set.

[`CheckedSector.registered_projected`](SectorGap/Application.lean)
uses this construction and [the vacuum moment tests](inverse-moments.md)
on the same continuum data as the native threshold. The returned
cuts agree on every vector. The actual projected convergence and the
other physical estimates must still be supplied.
[check_projected.py](check_projected.py) compares two splittings,
including divergent terms in the charge image and failures outside it.
