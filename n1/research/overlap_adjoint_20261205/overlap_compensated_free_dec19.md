# The compensated chiral mark on the free thermal overlap

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
adjoint overlap unrestricted normalization. OpenAI Codex `/root`, 19 December
2026, continuing merged PR #658.

**Status.** PR #658 proved that the first mark of #657 contains a compulsory
term of order `N^2`, and that the difference

\[
 Q_N=L(1/(2N))-\tfrac14L(1/N)
\tag{1}
\]

is equivalent to the required fourth trace.  This note determines the exact
ultraviolet scale of (1) on the identity gauge field with the physical
antiperiodic temporal spin character.  The result is a rigorous free
benchmark, not an interacting estimate or a replacement physical law.
The two masses in `Q_N` define a spectral diagnostic evaluated under
`E_0`; they do not replace or soften any terminal physical source.

## 1. Exact free symbol

Write the thermal momenta as

\[
 p_j={2\pi n_j\over N}\quad(j=1,2,3),\qquad
 p_4={2\pi(n_4+1/2)\over N},                             \tag{2}
\]

with the representatives in `[-pi,pi)`.  Put

\[
 a(p)=-1+\sum_{\mu=1}^4(1-\cos p_\mu),\qquad
 b(p)^2=\sum_{\mu=1}^4\sin^2p_\mu,qquad
 R(p)=\sqrt{a(p)^2+b(p)^2}.                              \tag{3}
\]

The squared singular value of the half-normalized overlap is

\[
 v(p)={1+a(p)/R(p)\over2}.                               \tag{4}
\]

It occurs in three symplectic-chiral quartets, one for each adjoint color.
For

\[
 r_N(p)={N^{-2}(1-v(p))\over4v(p)+N^{-2}(1-v(p))},       \tag{5}
\]

the exact compensated mark is therefore

\[
 \boxed{\qquad
 Q_N^{\rm free}=9\sum_{p}
             {r_N(p)^2\over1+3r_N(p)}.\qquad}            \tag{6}
\]

The temporal half shift makes `R(p)>0` and `v(p)>0` at every finite even
`N`; no zero mode or infrared regulator has been removed.

## 2. Uniform logarithmic bounds

Let

\[
 q(p)=\sum_{\mu=1}^4\sin^2(p_\mu/2).
\]

Since `a=-1+2q`, the identity

\[
 v={b^2\over2R(R-a)}
\tag{7}
\]

holds when `a<0`, and continuity gives the same limiting value at `b=0`.
For `q<1/2`,

\[
 b^2=4\sum_\mu\sin^2(p_\mu/2)
                     [1-\sin^2(p_\mu/2)]\ge2q,
\]

while `R<=sqrt(3)` and `R-a<=sqrt(3)+1`.  For `q>=1/2`,
`v>=1/2` if `a>=0`.  Consequently, on all momenta,

\[
 v(p)\ge q(p)/8.                                        \tag{8}
\]

If `q<=1/4`, then `a<=-1/2`, the denominator in (7) is at least one,
and

\[
 v(p)\le b(p)^2\le4q(p).                                \tag{9}
\]

For the representatives in (2), `sin(|p_mu|/2)>=|p_mu|/pi`.  Thus (8)
and (5) give

\[
 r_N(p)\le\min\{1,2/[N^2q(p)]\}
          \le\min\{1,1/(2|k|^2)\},                     \tag{10}
\]

where `k=(n_1,n_2,n_3,n_4+1/2)`.  Four-dimensional dyadic shells contain
at most `C 2^(4j)` points, so (10) proves

\[
 Q_N^{\rm free}\le C(1+\log N).                        \tag{11}
\]

For the reverse bound take, at every dyadic `M`, the box in which all four
positive components of `k` lie in `[M,2M)`, with
`4<=M<=N/(16 pi)`.  These half-open boxes are disjoint, contain at least `c M^4`
momenta, and obey `q<=1/4`.  Equations (5) and (9) give
`r_N(p)>=c/M^2`, hence every box contributes at least a fixed positive
constant to (6).  Therefore

\[
 \boxed{\qquad
 c\log N\le Q_N^{\rm free}\le C(1+\log N).
 \qquad}                                                \tag{12}
\]

This proves that the cancellation in (1) removes the false `N^2` target but
cannot be expected to produce a cutoff-independent constant.

## 3. Exact leading coefficient

For fixed sufficiently small `epsilon>0`, uniformly on
`|k|<=epsilon N`, Taylor expansion of (3)--(5) with a bounded remainder
gives

\[
 4N^2{v(p)\over1-v(p)}
       =4\pi^2|k|^2+O\left({|k|^4\over N^2}\right),
 \qquad
 r_N(p)={1\over1+4\pi^2|k|^2}
       +O\left({|k|^4\over
                 N^2(1+|k|^2)^2}\right).              \tag{13}
\]

The pointwise error in `r_N` need not be summable. For
`f(r)=r^2/(1+3r)`, however,

\[
 |f(r_N)-f(r_0)|
 \le C(r_N+r_0)|r_N-r_0|
 \le C{|k|^4\over N^2(1+|k|^2)^3},
\]

whose four-dimensional sum is `O_epsilon(1)`. Momenta with
`|k|>epsilon N` also contribute `O_epsilon(1)`.  Moreover the difference
between `r^2/(1+3r)` and `r^2` is summable because it is `O(|k|^-6)`.
The standard four-dimensional shell count, unchanged by the temporal
half shift, gives

\[
 \sum_{|k|\le N}{1\over(1+4\pi^2|k|^2)^2}
       ={1\over8\pi^2}\log N+O(1).                    \tag{14}
\]

Hence

\[
 \boxed{\qquad
 Q_N^{\rm free}={9\over8\pi^2}\log N+O(1).
 \qquad}                                                \tag{15}
\]

The coefficient includes all spin and adjoint-color multiplicities and the
physical thermal shift.

## 4. Perturbative interface and remaining physical estimate

Equation (15) fixes the scale that an interacting proof must preserve.  A
sufficient one-/two-loop statement, with all expectations taken under the
original massless physical law, is

\[
 E_0Q_N\le Q_N^{\rm free}
 +C_1g_N^2(\log N)^2+C_2g_N^4(\log N)^3
 +C_3g_N^6(\log N)^4.                                  \tag{16}
\]

Along any actual matched trajectory with `g_N^2<=C/log N`, (16) is
`O(log N)` and supplies the #654 fourth-trace event.  The powers in (16)
define a proposed sufficient marginal leading-log budget; no diagrammatic
derivation or bounded interacting remainder is proved here.  It requires
a uniform interacting remainder after the exact bulk cancellation, not a
classical dimension, a formal beta function, or the per-site pressure of
#658.  A chiral renormalization/anomaly identity may remove relevant
counterterms, but it must be established for the complete source and the
physical gauge law before blocking.

The result retains the antiperiodic thermal resonance in the free symbol. It
does not control accidental interacting kernels, charged saturation,
terminal images, the collar moment, the separated/charged tests, or the
exceptional source integral. No sector, image, source or research route is
pooled. No C14--C18 completion, continuum theorem, ledger edit or score is
claimed. Open PRs #600 and #603 are untouched.

Unlike #658's interacting action-shell estimates, (12)--(15) concern only
the identity background; unlike #600, they use no Wegner hypothesis or
local spectral averaging.

## 5. Reproduction

Run

```sh
python3 -I -B n1/research/overlap_adjoint_20261205/check_overlap_compensated_free_dec19.py
```

The checker evaluates the exact free symbol and compensated mark in temporal
slices, tests (8)--(10) on the full momentum grids, and measures convergence
to the coefficient in (15). It is a finite free-background replay, not an
interacting gauge quadrature or a verification of (16).
