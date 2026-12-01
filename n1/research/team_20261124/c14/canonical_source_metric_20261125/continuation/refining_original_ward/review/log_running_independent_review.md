# Distinct review of the quantitative running-coupling incompatibility

24 November 2026, America/Los_Angeles. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, coordinating agent `/root`.
Author of the additional lemma: `/root/quartic_reference_review`.
Author of the main original-prescription calculation:
`/root/quartic_full_space_review`. Task `C14-wilson`, Issue14/PR80.
This is a separately attributed AI mathematical review, not external
human refereeing or formal proof verification.

## Accepted text and exact inputs

I accept [the additional lemma](log_running_incompatibility.md), blob
`b8bfe9e1b732e60b145362065d1044b1f63c6c7c`, and equations (17)–(19c)
of [the main proof](../original_ward_refinement_interface.md), blob
`81d58761c4040b5eb3b83fe41916cf15d2def01c`, at their stated scope.
The primary actual signed estimate is PR81, commit
`43e9be571916c970549ea327bff3f362dd98b2b1`, section4 equations (9)–(10),
blob `8e02e5bcfed5d3b941a5ea8b4121582cc4758ed5`.
I read that input directly and recomputed the constants below.

The underlying original full-probe formulas have a separate mathematical
review and exact full-spinor check in this packet. My present acceptance
covers the new inequality and its interface, not an independent rerun of
the interval arithmetic. It retains the same factor `12g^2` in the
finite compact limit and in the actual running-coupling observable.

## 1. Complete finite-period lower bound

The electric numerator reduces exactly to

\[
\begin{aligned}
&-(3-w/2)w(w+2)+(w+2)\sum_i a_i(2-a_i)/2\\
&=(w+2)\left[-2w+\sum_{i<j}a_i a_j\right]\\
&=-(w+2)\sum_i(1-a_i/2)\sum_{j\ne i}a_j\le0.
\end{aligned}
\]

The last inequality uses every original momentum with `0<=a_i<=2`.
The magnetic numerator is nonnegative. At `t=N/3`, the complete
periodic kernel is positive with negative centered derivative; the
thermal kernel is positive with negative centered derivative. Each
of the two terms in the full nonzero-spatial-momentum `c_2` expression
is therefore nonnegative. This is a lower bound on their full sum,
with no change to the physical integration or source space.

The zero-spatial-momentum coefficient retains the magnetic `1/N`
and full electric `-2/N` contributions. The latter includes the
nonconstant temporal frequencies and harmonic term. Its value is

\[
\frac3{2uN^4}\frac{u^t+u^{2t}}{1+u^{3t}},
\qquad u=1+m,\quad 3t=N.
\]

For `-M/N^4<=m<=0` and `N^3>=M`, one has `u>=1-1/N>0`.
The two Bernoulli bounds give

\[
u^t+u^{2t}\ge2-\frac{M}{N^3},\qquad
1+u^{3t}\le2,\qquad u^{-1}\ge1.
\]

The complete leading column is consequently at least

\[
\frac3{4N^4}\left(2-\frac{M}{N^3}\right)
\ge\frac3{4N^4}.
\]

The identification with the original compact weak-coupling limit
also requires `N^4>=2592M`, which is explicitly present in the final
texts. The comparison is uniform over the entire stated mass interval.
Even periods divisible by three and `N>=12` keep the centered-current
and clover supports separated.

## 2. Actual physical source bound

I checked the original signed theorem's conditions, including its
period threshold, `g<=1`, `|m|<=1/2592`, positive `b=m+u`, and the
exceptional-field estimate. The lemma lists explicit eventual
conditions sufficient for all of them. It uses the original physical
thermal normalization across every Pfaffian kernel; it does not switch
to an absolute-Pfaffian ensemble.

The claimed prefactor follows from exact arithmetic:

\[
\frac{1+\eta N^{3/2}}{(1-\eta)(1-2\eta)}
\le\frac{5/4}{(3/4)(1/2)}=\frac{10}3,
\]
\[
\frac{10C}{3}\,
\frac{2\cdot146279772979200\log N}{K_0}\,
\frac{N^4\log N}{12K_0}
=\frac{5C\cdot146279772979200}{9K_0^2}
N^4(\log N)^2.
\]

Furthermore `d_t>=N/4` and `log(1+b/4)>=b/5` give the exponent

\[
-\frac{K_0N}{40\cdot146279772979200\log N}.
\]

The explicit final condition (11) in the lemma is exactly the
condition making the displayed bound at most `3/8` after multiplying
the actual normalized column by `N^4`; its right side is
`27K_0^2/(40C*146279772979200)`. All eventual thresholds hold for
each fixed positive `M,K_0`. No cofinal tiling restriction from a
different source theorem is inserted.

The triangle inequality therefore gives a complete same-mass
coefficient discrepancy of at least `3/(8N^4)`. Dividing by the
finite certificate's sufficient tolerance gives exactly

\[
\frac{3/(8N^4)}{1/(100N^8)}=\frac{75}{2}N^4.
\]

The zeroth-order discrepancy alone violates that stated sufficient
first-derivative comparison hypothesis. This is stronger than merely
observing that an available upper majorant is too large.

## 3. Scope decision

The fixed-period original Ward roots and the conditional interval
stability theorem remain valid. The new result rules out applying that
specific small-error continuation on bounded `N^4|m|` windows at
`g_N^2=K_0/log N`. It does not determine the ratio of two suppressed
Ward amplitudes, disprove the existence of another root, or exclude a
correctly displaced interacting critical mass.

The primary PR81 bound already supplies a one-sided necessary mass
displacement for polynomially visible covered sources. The new explicit
finite lower bound quantifies the failure of the proposed shallow-window
coefficient comparison. It does not complete B08, C14 or C15, and earns
no construction point. The next physical theorem must control the
complete residual and the actual determinant at the displaced mass.

**Decision:** accepted at the foregoing quantitative obstruction scope.
No finite numerical experiment is offered as proof of its eventual
uniform statement; the argument uses the displayed exact inequalities.
