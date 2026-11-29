# Independent analytic review of the complete temporal comparison

Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/oriented_acceptance_35`.
Human operator: Li Botao. The proof author is `/root/coarse_mass_35`.
This is a distinct internal AI analytic review, not external human
refereeing or formal proof certification.

## Frozen proof and read-only replay

Input: PR 218, commit
`c8b274878f901690f7f3a9e6861bcdaba3c1fdf3`, tree
`352b70b2cac5afa684992af3afd65d48dc84ab47`.

The reviewed `coarse/positive_mass_temporal_winding.md` has 25,839 bytes
and SHA-256 `a8ec683abd738ed69247756d718e875d06da62c22a2a6f3b2b8262ca2886d3e2`.
Its 16,368-byte verifier has SHA-256
`b33d18389e36b9de412f7a82e31ef43f85f60b7995483dca4b9826755dbf169b`.
The source registry has SHA-256
`73bbc4c524b530d1c42bfb9d9fc7f53d5f05d1e24be30bff1a7a323b25b06cb8`.

I independently matched all five source paths and their local bytes
to the freshly fetched, untruncated input tree. In particular the
massive transport supplier is pinned at the actual inherited
`b08_relative_transport_20261128/relative_current/` path. The records
are `coarse_reviewed_bytes.json` and `coarse_independent_replay.json`.
The read-only replay passed all five declared exact scientific groups;
all ten reviewed coarse files were unchanged before and after replay.
The source-pin checks are provenance checks, not additional scientific
groups.

## 1. Spatial inverse, temporal support and Pfaffian orientation

**Accepted within its stated positive-mass, absolute-error scope.**
The Hermitian part of the entire time-diagonal spatial Wilson block
is `(1+m)I` plus a sum of positive squared covariant differences.
Its inverse norm is at most `1/(1+m)`. The complete temporal hopping
has norm one: its two diagonal spin factors sum to the identity and
their cross terms vanish. Both factors remain in the original matrix.
Consequently the full temporal Neumann series converges in operator
norm for `m>0`, without a spatial hopping truncation.

An order-`k` term contains exactly `k` temporal hops. A closed term
cannot distinguish the two real spin structures before `N` hops.
A term connecting original fermion supports inside a seam-free arc
of length `L` cannot distinguish them before `N-L` hops. The same
vanishing holds for the full matrix block between all row supports
inside that arc, so a multi-slice source row introduces no hidden
count of time slices into the norm estimate.

The full Hermitian part of `D_W(m)` is at least `mI`. Gamma-five
Hermiticity and this accretivity imply a positive determinant at
positive mass for both spin structures. The oriented normalized
Pfaffian is continuous and nonzero on the positive-mass half-line;
its positive large-mass leading term fixes its positive sign. This
retains the original orientation and does not replace a Pfaffian by
its absolute value. Scaling the temporal hopping from zero to one
preserves accretivity and gamma-five Hermiticity, fixing the real
trace-logarithm branch used in the comparison.

The factors in the logarithmic bound are exact:

\[
\frac12\,2(12N^4)
\sum_{k=N}^{\infty}\frac{(1+m)^{-k}}k
\le\frac{12N^3}{m(1+m)^{N-1}}.
\]

One factor two is the difference of two full traces; one half is
the Pfaffian logarithm. The actual partition comparison follows by
integrating the common positive Wilson gauge weight. Normalization
costs a second copy of the pointwise logarithmic budget. On two
independent histories the normalized product-density exponent is
`48N^3/[m(1+m)^(N-1)]`, as displayed in the proof.

## 2. Complete source support and the surviving mixed pairing

I checked the original product, Wilson, Bianchi, force and point-split
cubic terms. Every fermion row of `B_0` lies at its center or an adjacent
slice; the wider gauge-clover support stays in its coefficient. This
gives exactly the stated arc lengths `t`, `t+1`, `t+2`, `t+3`, `t+6`
and `t+8`. At the largest original coarse support, `N-L>=16` for all
admitted periods, including odd admitted periods.

All signed Wick pairings are included before applying absolute bounds.
The polynomial extension uses uniform absolute coefficient and row
norm bounds over the full compact gauge space, or retains those weights
inside the integral. The numerical coefficient sum of the complete
cubic source is not evaluated in this packet; its homogeneous bound
does not delete any cubic term. The global mass insertion is handled
by the full connected response rather than assigned a local arc.

For the actual complete linear readouts, the original row norms give

\[
4\cdot12\cdot12=576,\qquad
4\cdot12\cdot6=288,\qquad
2\cdot576\cdot288=331776.
\]

The electric/electric cancellation remains the exact source identity
before the estimate. In each numerator product the unaffected full
propagation factor is retained, so the direct covariance exponent is
`(N-t-1)+(t-1)=N-2`. The two direct changes and the two signed products
give `331776*4`. For the original unfiltered determinant both possible
direct changes have exponent `N-1`. The density contributions retain
`2t-2` and `2t-1`, respectively. These facts independently verify both
full absolute enclosures in equation (13c). The two original gauge
histories have not been identified. Neither periodic nor antiperiodic
signed center is evaluated by these enclosures.

## 3. Connected responses and normalization contacts

The mass derivative inserts an additional spatial inverse at each
of the `k+1` positions in the exact order-`k` term. Its tail is

\[
2\sum_{k=N-L}^{\infty}(k+1)(1+m)^{-k-2}
=\frac{2[1+(N-L+1)m]}{m^2(1+m)^{N-L+1}}.
\]

This differentiates the convergent operator series, not a numerical
upper bound. The full Pfaffian score is `Tr(D_W^(-1))/2`; its diagonal
winding onset is `N`, yielding the stated score-difference bound
`12N^4/[m(1+m)^N]`.

For equation (18), changing the source in the covariance contributes
`24rN^4`, changing the complete mass score contributes `24N^4`, and
changing the product expectation and both mean factors contributes
`18N^4`. The conditional derivative adds the remaining `r` in the
normalized-density term. Thus the complete connected subtraction is
present, including the global mass insertion and the eight-gluino
case for two cubic sources with that insertion.

The gauge score is exactly `-S_W/4`, with absolute bound `12N^4`.
Its two source-change factors and three measure-change terms yield
`48rN^4` and `36N^4` in equation (21). The derivative of the original
cubic coefficient `1/beta` remains `-1/beta^2` times that same complete
polynomial. Every additional derivative of the original current
normalization in equation (18a) is retained. No derivative of a
fixed-parameter polar representative is silently dropped.

## 4. Verification and original acceptance

The verifier uses all 36 Majorana coordinates on an entire
`3 x 1 x 1 x 1` lattice with noncommuting adjoint holonomies. Its
mass is `1/2`, outside the original mass cap. It checks full oriented
Pfaffians and two-, four-, six- and eight-source coefficients with
exact Gaussian rational arithmetic. Its source rows are generic
algebraic tests. This is a method check, not an admitted physical
period, a physical current evaluation or a signed endpoint result.

The all-volume proof does provide a real absolute comparison at the
actual `beta_N=4 log N`: for each fixed positive admissible mass and
fixed finite original source list, its polynomially weighted
spin-structure difference budgets tend to zero. It gives no uniform
extension to zero or negative mass, and no relative bound for the
complete separated-current signal. The explicit comparison with the
available current anchor shows that this particular conversion of
absolute estimates does not close the relative error. That statement
concerns the computed budget, not the actual error.

The periodic law still contains the full Wilson breaking source.
No negative or positive physical numerator family, determinant
exclusion at a small residual, or admissible tuned family has been
obtained. The result therefore earns zero new completion credit under
the unchanged original criteria; the reviewed score remains
`1011/25=40.44`.

**Signed:** ChatGPT, GPT-6 Astra Pro, `/root/oriented_acceptance_35`.
