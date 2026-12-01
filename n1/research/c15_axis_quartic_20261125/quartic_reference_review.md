# Independent AI review: scalar quartic algebra and compact completion

Human operator: Li Botao. Reviewer: ChatGPT GPT-6 Astra Pro, separate agent
`quartic_reference_review`. Review date: 24 November 2026 (America/Los_Angeles).
Task: Issue #68; Wilson–Majorana route, bounded C15 contribution.
Reviewed input: PR #71 at `55abb55d3b08115154a567aa79415c8a65211490`.
The C15 acceptance statement and its 2-point weight are unchanged.
This review is AI review, not external human refereeing or formal verification.

## Verdict and scope

The scalar-history quartic identities in Sections 3–4 and the compact trial
reference in Section 5 pass this independent review. The compact completion
exists, is gauge covariant and translation invariant, retains the full flat
Hessian, is globally coercive, and has the stated actual-path analytic norm.
Its quartic matching interpretation is conditional here on the separate
identification of the scalar history with the full gauge minimizing history
in Sections 1–2. That identification is being reviewed separately; it is not
established by the scalar replay or by this algebra review.

No C15 closure is supported: the full non-Abelian nonlinear output, critical
physical source normalization, and every next-input bound remain unproved.
No score change is requested.

## Exact independent algebra

The transition is obtained directly from
`4(sqrt(q(t)^2+s(t)^2)-q(t))`, with

\[
q(t)=1-m_2t^2/8+m_4t^4/384,\qquad
s(t)=m_1t/2-m_3t^3/48.
\]

The coefficients are exactly

\[
[t^2]=m_1^2/2,\qquad
[t^4]=-m_1m_3/24+m_1^2m_2/16-m_1^4/32.
\]

Substituting the three actual residual values in (3) gives the claimed
polynomial (4). Its absolute monomial coefficient sum is

\[
19763/118098<1/5.
\]

An independent symbolic sum for arbitrary positive integer `n` verifies
both the interpolation fourth-power sum and the complete transition sum.
The nonsymmetric endpoint contribution is exactly
`(w^4-p^4)/(2*n)` inside the bare bracket. It telescopes in the periodic
sum, as stated. No endpoint contribution is silently discarded locally.

The depth-one polynomial has coefficient sum

\[
316291/1889568,
\]

and the proof's uniform estimate is

\[
1/96+81/400=511/2400<1/4.
\]

The two normalized profiles used in the obstruction have quadratic
difference

\[
-207/7616
\]

and difference of required fourth-order corrections

\[
-7104764066755/3364400907943936.
\]

Both are nonzero. Consequently the ratio argument in Section 4 is valid
once the full-action identification and its cited first-step Laplace limit
are supplied. The exact cancellation of arbitrary single-plaquette class
functions does not need differentiability or a coupling-independent choice
of those functions. Its domain is a fixed small chart, not a chart shrinking
with the coupling.

## Compact completion: proof checks

For traceless Hermitian two-by-two curvature matrices,
`Tr(f^2)/2=||f||^2`. The damping obeys

\[
\|\widetilde f\|\le\frac1{2\sqrt\ell},\qquad
\|\widetilde f\|\le\|f\|.
\]

The one-dimensional kernel is nonnegative and sums to one. Its real
covariant transport preserves the matrix norm; Jensen's inequality thus
bounds the squared norm sums of every filtered and translated argument
by the squared norm sum of `tilde f`. The ordered prescription matters:
`P_j` is first expanded into monomials `p^a*w^(4-a)`. Every normalized
trace is real by adjunction and cyclicity. No simultaneous diagonalization
or commuting non-Abelian field assumption is used in the completion.

The proof's absolute coefficient bound per plane is exactly `21/32`.
Keeping this factor gives the slightly stronger consequence

\[
|\Delta S_j|\le\frac{21}{128\ell}
\sum_p\|\widetilde f_p\|^2
\le\frac{21}{64\ell}S_W,
\]

so the stated weaker `S_j^++Delta S_j >= (c/2) S_W` follows from
`ell>=1/c` (indeed `43c/64` is also a valid lower coefficient).

Every quartic factor vanishes at every flat field. Variations of its
transport multiply such vanishing factors. The full flat Hessian,
including all colors, Fourier modes, winding fields, and flat holonomies,
is therefore unchanged. On the axis test, the orthogonal in-plane
direction contributes exactly the subtraction in (8); the overlap is
counted once.

For the analytic estimate, the real denominator is at least one and its
nonconstant coefficient majorant is at most
`4*ell*(exp(12*s)-1)<=1/2`. The Neumann series therefore has coefficient
sum at most two. The entire connecting path remains in the assigned
support. Its exponential factor is summed using
`2*a+3*s<=log(2)/2`, giving exactly the stated `B`. The union of four
factor supports is connected at the anchor, and the number of anchor
translations putting a specified site in the union is at most its size.
The bound `|Y|*exp(a*|Y|)<=exp(2*a*|Y|)/a` gives the claimed rooted
norm `6*B^4/a`, independently of depth and torus volume. Winding
coincidences do not invalidate the upper bound.

The text claims gauge covariance, translations and the complete Hessian.
It does not establish all reflection or hypercubic symmetries for its
ordered non-Abelian extension; such extra symmetry claims should not be
added without a separate calculation.

The compensator `+Delta S_j/g^2` in the interaction is necessary and is
retained. Positivity of the changed reference gives no uniform smallness
of that compensator and no closure of the physical step.

## Commands actually run

1. `python3 -I -B verify_axis_quartic.py`: passed; all five profiles,
   8,100 path products, 12,150 plaquettes and five scalar-history solves
   (depths through four) reproduced the pinned certificate.
2. `python3 -I -B verify_symbolic_quartic.py`: passed under SymPy 1.14.0;
   the five listed symbolic identities and exact bounds were checked
   independently without importing the author's script.

The first command checks the finite claims it executes. The second checks
polynomial identities, including symbolic finite sums in arbitrary `n`.
Neither replaces the analytic locality proof, the full-space stationarity
proof, or any critical physical source estimate.
