# Independent review of the sixth-order axial calculation

Human operator: Li Botao. AI reviewer: ChatGPT GPT-6 Astra Pro,
agent `quartic_full_space_review`. Date: 2026-11-24 (America/Los_Angeles).
Issue #68; Wilson–Majorana route; bounded C15 calculation.
Original PR #71 input: `55abb55d3b08115154a567aa79415c8a65211490`.

**Decision: accepted at the stated fixed-depth, finite-volume axial scope.**
The sixth-order kernel, stationary-profile correction, and three complete
first-step link checks are correct. The evidence does not close C15 or prove
a uniform nonlinear chart.

This reviewer authored the nonlinear axial reduction used as an input to the
calculation. The present review independently checks the root agent's new
sixth-order algebra and programs; it is not an independent review of that
input lemma. Agent `quartic_reference_review` separately reviewed that lemma.

## Exact files reviewed

The following are Git blob identifiers of the reviewed bytes:

| File | Git blob |
|---|---|
| `verify_axis_sixth.py` | `a32e0357efbcf99931b6b3a2c8f13e282cf73ea6` |
| `verify_sixth_full_links.py` | `321ca768def4b47d633ba23d6a742d93829b950c` |
| `axis_sixth_certificate.json` | `9ee067c975b7f4c2fd5e97a4d039225240c37385` |
| `sixth_full_links_certificate.json` | `fb4806ce3c8d0b8573294fb56df47455c0d790da` |

All four files are in `n1/research/c15_axis_quartic_20261125/`.

## Transition coefficient

For the existing path moments \(m_k\), the real and imaginary parts of the
relative Cartan path mean through the required orders are

\[
 1-\frac{m_2t^2}{8}+\frac{m_4t^4}{384}
     -\frac{m_6t^6}{46080},
 \qquad
 \frac{m_1t}{2}-\frac{m_3t^3}{48}
     +\frac{m_5t^5}{3840}.
\]

Squaring, adding, and applying the degree-six part of the square-root series
to the original cost \(4(a-q)\) gives exactly

\[
 \frac{m_1^6}{256}
 -\frac{3m_1^4m_2}{256}
 +\frac{m_1^3m_3}{192}
 +\frac{m_1^2m_2^2}{128}
 -\frac{m_1^2m_4}{768}
 -\frac{m_1m_2m_3}{192}
 +\frac{m_1m_5}{1920}
 +\frac{m_3^2}{1152}.
\]

The sixth moment cancels. I independently derived this expression with exact
symbolic arithmetic rather than importing `kernel6`. It agrees identically
with the implementation. For equal path angles it reduces to
\(m_1^6/11520\); for zero mean it reduces to \(m_3^2/1152\).

Differentiating the quartic transition with respect to each original path
angle also gives exactly `kernel4_gradient`, including its factor equal to
the reciprocal of the number of paths. The implementation uses that factor
correctly for both three-angle scalar means and 81-angle physical means.

## Stationary-profile correction

The quadratic Hessian is assembled from the original scalar-history
nonnegative squares, with every internal profile coordinate retained.
The fine Wilson term has transverse multiplicity \(27^j\), and transition
\(i\) has multiplicity \(27^{j-i}\). Each derivative of
\(3y_{i-1}-y_i\) contributes the factors 3 and -1 used in the code.

The cubic minimizing-profile correction solves the quadratic Hessian applied
to that correction equals minus the quartic gradient. Therefore its
degree-six energy contribution is minus one half of the quartic gradient
paired with the inverse quadratic Hessian and the same gradient. Equivalently,
it is one half of the quartic gradient paired with the cubic correction.
The implemented `sixth_relaxation` is exactly this number.

The unknown fifth-order profile correction cannot contribute at degree six:
its coefficient is the full linear stationary gradient, which vanishes.
The script also checks the equivalent expression obtained by substituting
the cubic profile into both the quadratic and quartic action.

## Complete physical-link cubic check

The second script independently enumerates every original plaquette and all
ordered connector–triple-line–reverse-connector paths. It differentiates in
every fine Cartan link coordinate. The two remaining color derivatives vanish
by the constant Cartan stabilizer, as proved in the analytic reduction.

Its direction-1 cubic lift includes both the cubic direction-2 profile
difference and the centered third moment of the linear direction-1 path
angles. After adding this longitudinal phase correction, every direction-1
transition has sixth-order coefficient exactly zero.

The checks give:

| Coarse periods | Cartan link coordinates | Plaquettes | Original ordered paths | Nonzero linear gradients | Nonzero cubic gradients | Minimized sixth-order density |
|---|---:|---:|---:|---:|---:|---:|
| (1,2,1,1) | 648 | 972 | 648 | 0 | 0 | 39747622863/3379315417784390 |
| (2,3,2,2) | 7776 | 11664 | 7776 | 0 | 0 | -10905981723/175921860444160 |
| (1,3,1,1) | 972 | 1458 | 972 | 0 | 0 | -351580015794035717/909329599048596848640 |

The profiles are respectively
\((1,-1)\), \((1,-1/2,-1/2)\), and \((2,-1/3,1/7)\).

Without the longitudinal phase correction, the additional direction-1
sixth-order densities are respectively

\[
 \frac{160000}{18631670971498641},\qquad
 \frac{289}{9895604649984},\qquad
 \frac{5654141672393}{19334620599770790494208}.
\]

All become exactly zero after the correction. Thus the longitudinal
construction is tested by cases with a nonzero error when omitted.

## Commands and outcomes

I ran, from the repository directory:

```sh
python3 -I -B n1/research/c15_axis_quartic_20261125/verify_axis_sixth.py
python3 -I -B n1/research/c15_axis_quartic_20261125/verify_sixth_full_links.py
```

Both completed with exit status zero. Their parsed JSON outputs agree exactly
with the corresponding recorded certificates. The scalar replay includes
four distinct first-step profiles and the alternating profile at depths two
and three. The separate complete-link replay covers the three first-step
geometries in the table.

I also ran an independent exact symbolic square-root expansion for the
transition coefficient, verified the equal-angle and zero-mean
specializations, and computed the file blob identifiers above.

## Accepted scope

The finite calculations verify the stated rational coefficients and Euler
identities. Their identification with derivatives of the true compact
minimum uses the separately reviewed nonlinear axial reduction at each fixed
depth and finite volume. These checks do not prove depth-uniform analyticity,
general non-Abelian scalar matching, physical source normalization, or the
full next-output membership required by C15.

