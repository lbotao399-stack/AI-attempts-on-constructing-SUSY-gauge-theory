# What choosing a fixed smaller coupling can and cannot supply

Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro,
`/root/tuning_scope`. 27 November 2026, America/Los_Angeles.
Exact input: `47c86c54fef029f2fd68d024d02c39a605bd7459`.
Original Wilson–Majorana B08.3, Issue 149, PR 166.

This is a source and strategy audit. It imports the established physical
theorems and derives their precise fixed-coupling consequences. No actual
tuned-mass existence, new acceptance clause or additional credit is claimed.
The immutable inputs and the exact local copies used for the historical
root and recentering analysis are pinned in
[source_registry.json](source_registry.json).

## 1. The exact unfinished acceptance

The current B08.3 leaf requires actual bare masses at every cutoff required
by the construction and at its prescribed physical coupling. Either exact
zeros or controlled residuals with the original scaled Ward mass tending
to zero suffice. Endpoint signs, uniqueness and a positive slope are not
mandatory if another existence proof is supplied. Uniform compatibility of
the choices and the complete critical source/locality identification are
the distinct B08.4 and B08.5 obligations.

The original condition itself specifies

\[
t_N=N/3,\qquad g_N^2=K_0/\log N,\qquad K_0>0\text{ fixed},
\qquad N\mathfrak m_N(m_N)\longrightarrow0.
\]

Thus a smaller fixed positive `K_0` is permitted by that prescription.
A different coupling chosen separately at each cutoff from its available
weak-coupling interval is not the prescribed family. The acceptance excerpt
is recorded separately, without altering the ledger.

## 2. The current conditioning rectangle eventually admits every fixed constant

For every fixed positive rational `K_0`, the existing complete conditioning
rectangle `4 <= beta <= 4N` contains the exact coupling
`beta_N = 4 log N/K_0` whenever the admitted cutoff satisfies

\[
N\ge16,\qquad N\ge K_0^{-2},\qquad
N\ge3^{\lceil K_0\rceil}.
\tag{1}
\]

Indeed, `log 2 < 1` gives `log 16 < 4`. The derivative of
`sqrt N-log N` is nonnegative for `N>=4`; hence

\[
\log N\le\sqrt N\le K_0N.
\]

The convergent positive series
`log 3 = 2[(1/2)+(1/2)^3/3+(1/2)^5/5+...]` gives `log 3 > 1`, so

\[
\log N\ge\lceil K_0\rceil\log3\ge K_0.
\]

Both inequalities together give exactly

\[
4\le\frac{4\log N}{K_0}\le4N.
\tag{2}
\]

The existing rational logarithm enclosure divided by `K_0` therefore
certifies this exact coupling. This is a domain inclusion, not a tuned
mass. It shows that the finite conditioning rectangle itself is not an
obstruction to a new proof that needs a small fixed coupling constant.

## 3. The old un-recentered determinant comparison still loses its signal

The full compact Ward-root theorem, section 4, proves that at zero bare
mass the scaled determinant loses one half of its ordered weak-coupling
value at a positive squared coupling no larger than

\[
\frac{30\cdot146279772979200}{\rho}\frac{\log N}{N}.
\]

At the original separation `rho=1/3`, its coefficient is exactly

\[
90\cdot146279772979200=13165179568128000.
\tag{3}
\]

For every fixed `K_0>0`, the prescribed squared coupling eventually
exceeds that comparison-loss scale:

\[
\frac{K_0}{\log N}>
13165179568128000\frac{\log N}{N}.
\tag{4}
\]

There is an elementary explicit sufficient threshold for this ordering.
For `N>=2^16`, `log N <= N^(1/4)`: the inequality is true at `2^16`
because `16 log 2 < 16`, and its right-minus-left derivative is
nonnegative for `N>=2^8`. Consequently

\[
\frac{N}{(\log N)^2}\ge\sqrt N.
\]

Thus (4) holds whenever

\[
N\ge2^{16},\qquad
N>\left(\frac{13165179568128000}{K_0}\right)^2.
\tag{5}
\]

The imported half-loss theorem has its own sufficiently-large-cutoff
admission conditions; (5) establishes the ordering of the two scales
once those conditions also hold. It is not a new explicit cutoff bound
for all the imported physical estimates.

This calculation does not forbid roots at the prescribed coupling and
does not bound the ratio of two suppressed amplitudes. It shows why
choosing a smaller fixed constant cannot alone validate the old complete
amplitude comparison near the free critical center. A new relative
Ward-numerator estimate after an actual additive recentering remains a
substantive way forward.

## 4. Which existing recenterings are actual physical suppliers

The constructed reference mass chart proves explicit reference slopes
between `99/100` and `101/100`, a critical center of order `N^(-4)`, and
endpoint margins `99/(100N)` for `N>=10^37`. Those quantities belong to
the ordered compact reference. Its text explicitly leaves the interacting
additive shift unconstructed.

The exact bare-block recentering has a different genuine physical scope.
At every compact gauge field, with the full original normalized conditional
law, it proves

\[
\operatorname{Re}D'(m)\ge\frac{3m}{1+m}I,
\qquad |m|\le1/108.
\]

It preserves the complete source rows, contact terms and fine fluctuation
operator. However, its extracted scalar `3m/(1+m)` has not been identified
with the original physical Ward mass. The complete interacting remainder
and next-input estimates are explicitly unproved there. Its zero therefore
cannot serve as the missing B08.3 physical zero without a new comparison.

The terminal Ward-root stability theorem already supplies the conditional
transfer once the full amplitude, derivative and source comparison meets
its displayed margins. It does not contain an unused uniform coupling
radius. Its section 5 expressly leaves the period-dependent weak-coupling
threshold unquantified and retains the exact matching obligation between
the original Wilson reference and a repeatedly blocked operator.

## 5. Global optimization and parameter selection do not add nonemptiness

The new scalar certificate evaluates any proposed mass at the exact
coupling and searches all rational strict-witness neighborhoods. The local
common-zero theorem explains which holes in the mass quotient are removable
and which are genuine poles. Those results certify success if the physical
inequality has a witness. They do not show that its negative set is nonempty.

Even a method that rigorously computed the global infimum at every cutoff
would still have to prove the required scaled sequence of infima tends to
zero. A finite collection of computed cutoffs cannot supply that limit.
The original acceptance does not require a uniform mixing bound, so
nearby regular witnesses approaching a removable mass zero must remain
eligible. Conversely, a canceled common-zero point itself remains outside
the original mass prescription.

The genuinely missing estimate is therefore an actual signed endpoint,
an admissible root-continuation theorem reaching the prescribed coupling,
or another physical construction proving strict residual witnesses on
the required cutoff sequence. The existing per-cutoff conditioning and
root stability already provide the evaluation and transfer machinery.
