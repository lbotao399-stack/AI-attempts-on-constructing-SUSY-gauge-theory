# Two comparisons on the original Wilson law

Write $M_O$ for the oriented massless amplitude, $P_m$ for the norm of
the vacuum gluino integral at auxiliary mass $0<m\le1$, and
$Z_\mu(m)=\int P_m\,d\mu$. Here $\mu$ is the Wilson weight law and $\nu$
includes the strip tilt. The target is $\int M_O\,d\mu / Z_\mu(0)$.
Neither comparison divides by the massless Pfaffian at a fixed link field.

## Changing the law

[StripMassRecovery.lean](StripMassRecovery.lean) uses the nonnegative
transfer numerator $t$ to construct

$$
z=\frac{Z_\mu(m)}{Z_\mu(0)}
\left(\frac{t}{Z_\nu(m)}+a\right),\qquad a\ge0.
$$

Put $R=\int M_O\,d\nu/Z_\nu(m)-\int M_O\,d\mu/Z_\mu(m)$.
The error is at most
$Z_\mu(m)(B\,\mathrm{heatError}+|R+a|)/Z_\mu(0)$.
Here $B$ bounds the weighted word sum in
[strip_word_comparison](StripWordComparison.lean).
Only the original law needs an upper bound on a partition ratio.
The tilted denominator is positive by the finite measure comparison.
[StripMassResponse.lean](StripMassResponse.lean) supplies the integral
of local responses along the strip tilt. The one-sided estimate
[keeps the favorable real part](StripOneSided.lean).

## Freezing the strip

[StripFrozen.lean](StripFrozen.lean) fixes the shared planes and the positive
half of the strip, reflects that data and fills the interiors with
independent Haar fields. On each resulting fiber the strip tilt is constant.
The mass-normalized diagonal reading and its reflected reading have average
$D(U)$, defined in [StripPrediction.lean](StripPrediction.lean).
The second comparison uses

$$
E=\int (P_m D-M_O)\,d\mu,\qquad
\frac{B\,\mathrm{heatError}\,Z_\mu(m)+|E+b|}{Z_\mu(0)},\qquad b\ge0.
$$

The latter expression bounds the distance to a nonnegative number.
For a half-strip function $A$, the identity
$M_O(U)=P_m(U)(A(U)+A(\theta U))/2$ on the nonzero Wilson support
implies $E=0$ by [stripMixed_additive](StripCancel.lean).
That identity has not been proved for arbitrary physical insertions.

## Graded families

[StripFieldEstimate.lean](StripFieldEstimate.lean) takes the smaller
of the two errors after combining the parity sectors.
For words of length at most $k$, coefficient sum bounded by $A N^e$,
mixing row sum bounded by $R N^a$, $m^{-1}\le N^d$ and
$Z_\mu(m)/Z_\mu(0)\le D N^r$, the heat contribution is at most

$$
393372 D\big(A(12R)^k\big)^2/N.
$$

[The rate theorem](StripFieldUniform.lean) requires $R\ge1$, even
$N\ge393372$, $\log N\ge 2(e+(a+d)k)+r+d+9$, the stated locality,
positive support and parity hypotheses. A sufficient estimate on each
strip site at each interpolation time is distance at most
$C(\log N)^q/N^{4+r}$ from the nonpositive real axis
([StripFieldPower.lean](StripFieldPower.lean)).
[StripFamily.lean](StripFamily.lean) carries a vanishing residual to
ordered Schwartz families of different ranks, given convergence and
the one-sided orientation comparison for the Schwinger form.

The partition ratio, decay of the residual, orientation comparison
and physical convergence along the tuned sequence still need proofs.
No positive physical mass gap is assumed. These statements do not close
Steps 05, 14 or 18.
