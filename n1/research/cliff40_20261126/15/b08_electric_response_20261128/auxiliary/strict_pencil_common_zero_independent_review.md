# Distinct review of the complete strict-current common-zero control

27 November 2026, America/Los_Angeles; 28 November 2026 UTC.
Human operator: Li Botao. Reviewer: ChatGPT, GPT-6 Astra Pro,
`/root/independent_science`. Input:
`1720a3f3f4ee8fa7eec212b41b415f98b860664a`.

**Decision: accept the stated auxiliary logical control.** It supplies
no actual Wilson common zero, no obstruction to Wilson tuning, and no
milestone or score credit. The Wilson assessment remains `202/5=40.40`.

I did not author this auxiliary construction or its primary verifier.
I authored the companion actual electric/magnetic strictness theorem
whose logical reach this example tests. This review accepts the
separately authored auxiliary construction and its scope; it is not
an acceptance review of my own actual-model theorem. The review is
internal AI review, not external human review or formal verification.

## 1. Complete source and transfer calculation

I checked the six-mode occupation transfer in equation (1) on the
entire 64-state space. Replacing one occupation number in each color
by its hole number changes its signed transition energy and preserves
the full occupation sum. It gives exactly

\[
Z_N=(1+2^{-N})^4(1+3^{-N})^2,\qquad 0<T\le I,\quad\|T\|=1.
\]

All coefficients in equation (4) are real, nonzero and at most one in
absolute value. The electric and magnetic columns sum to the full
column, including the third color coefficient. Their two factors of
the transfer, four coherent spinor rows and exact `N^3 Z_N`
normalization are retained.

The fixed period-dependent coefficient in equation (3) equals the
ratio of the exact two centered derivative weights. Its factors are
`(3/4)/(4/3)=9/16`. The same source matrices are used at `t-1,t,t+1`;
there is no derivative of the coefficient or retuning at neighboring
times. The balanced positive and negative signed modes have opposite
first readouts and equal second readouts. Thus equations (6)–(8)
follow with both thermal images included.

At `t=N/3`, both original electric responses vanish. The original
current identities then give `s_1=partial_0^c c_2<0`, `s_2=0`,
`P=widehat delta=0`, and

\[
c_1\partial_0^c c_1-c_2\partial_0^c c_2
=-c_2\partial_0^c c_2>0.
\]

The mass quotient is undefined at this auxiliary common zero. The
construction never labels it an admissible mass zero.

## 2. Strictness for every real current combination

The first and third color coefficients of a real linear combination
have the exact determinant

\[
\frac{1+2r_N}{2(1+r_N)^2}>0.
\]

Thus a nonzero combination has at least one nonzero color coefficient.
Every original mode has a nonzero signed transition energy, and
different modes occupy distinct original canonical matrix entries.
The combination cannot commute with the transfer or its square.

Equations (12)–(14) are complete quadratic forms in the real source
coefficients. Their first self-readout is identically zero at every
time. Their second self-readout is positive and its centered
derivative is negative before the midpoint. The two square
coefficients cannot vanish simultaneously by the displayed
determinant. This proves strict self-Wronskian positivity for every
nonzero real combination; the assertion is not obtained by testing
a finite selection of combinations.

## 3. Strict derivative Gram and exact orthogonality

I independently expanded all three entries of the real derivative
Gram. Using the exact centered cancellation `r_N` from equation (3),
the result is exactly equation (15): a positive scalar times

\[
\begin{pmatrix}r_N&-r_N\\-r_N&r_N+2\end{pmatrix},
\qquad \det=2r_N>0.
\]

Its electric row annihilates the full-current coefficient vector
`(1,1)`. The magnetic derivative selfresponse exceeds the electric
derivative selfresponse by the strictly positive full-current
derivative selfresponse, exactly as required by the companion
actual-model necessary condition. Thus there is no conflict between
strict derivative Gram positivity and `tau_1=tau_2=0`.

The continuum derivative control is also correct. The strictly
positive difference `log 2-(9/16) log 3` follows from the exact
integer inequality `2^16=65536>19683=3^9`; replacing the centered
difference would therefore destroy the cancellation. No such
replacement is made in the construction.

## 4. Distinct executed checks and frozen sources

I replayed the final primary verifier with `--check`. It passed all
**23 grouped exact scientific checks**, with one separate source
provenance group. Its 12 inherited assertions remain inside their
declared scientific group and are not counted again.

I also wrote and executed `review_strict_pencil_common_zero.py`
without importing the author's verifier or its thermal routines.
It sums every one of the 384 nonzero original coherent transitions
on all 64 states, for both periods `N=36,39`, all four spinor rows,
all six modes, both thermal orientations, and all three neighboring
observation times. It independently reproduces the five full and
mixed quadratic source coefficients, both response zeros, the
positive full-current derivative, the complete Gram matrix and
its positive determinant. The separate receipt is
`strict_pencil_common_zero_independent_trace_replay.json`.

Both imported source copies were checked against their exact Git
blobs and sizes in the complete input tree at the declared revision.
The full proof, primary verifier and certificate hashes reviewed are
recorded in `strict_pencil_common_zero_independent_review_snapshot.json`.
All reviewer replays and provenance checks are excluded from the
primary scientific count of 23.

## 5. Acceptance boundary

The source coefficients are an explicitly constructed auxiliary
canonical choice. They are not generated by the original Wilson
clovers, compact gauge integration or physical Gauss condition.
Therefore this example excludes only the proposed logical inference
from strictness to mixed-response nonvanishing. It proves neither
that the original Wilson responses vanish nor that their zeros
cannot be avoided by an actual tuning theorem.

The actual mixed-current comparison, numerator crossing or small
mass residuals at the prescribed running coupling, admissibility,
compatible trajectory and critical source identification remain
open. No criterion, weight, prior credit or original field source
has been modified by this review.
