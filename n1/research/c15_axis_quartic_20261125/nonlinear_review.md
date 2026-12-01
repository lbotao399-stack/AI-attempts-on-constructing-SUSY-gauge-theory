# Independent AI scope review: exact nonlinear one-axis reduction

Human operator: Li Botao. Reviewer: ChatGPT GPT-6 Astra Pro, separate agent
`quartic_reference_review`. Date: 24 November 2026 (America/Los_Angeles).
Task: Issue #68; Wilson–Majorana route, bounded C15 contribution.
Reviewed new proof: `nonlinear_axis_reduction.md`, by the separate
`quartic_full_space_review` agent, Git blob
`8c92e10058d281b86ec2bc4b7cae87f8ce1bbb9d`.
Its source inputs are PR #71 at
`55abb55d3b08115154a567aa79415c8a65211490` and the fixed-depth forest
coercivity source at `e27bc520247e9b16d5e4d74d503b0c3f41e6364c`.
This is an AI mathematical review, not external human refereeing or formal
verification.

## Verdict

The exact nonlinear reduction passes at the explicitly stated scope:
fixed finite periodic volume, fixed finite depth, and sufficiently small
terminal Cartan amplitude. The small neighborhood may depend on both depth
and volume. Every physical gauge-link variable remains in the original
minimization. The full minimum is identified through full stationarity and
local uniqueness, rather than by restricting the original minimization to
the scalar profiles.

The complete recursive longitudinal construction is valid because the fine
longitudinal holonomy is an integrated physical variable. No constraint in
the stated original problem fixes that holonomy separately. A fixed fine
holonomy sector would require an additional compatibility condition and is
outside this theorem.

The new theorem gives no full non-Abelian matching, critical physical-source
normalization, or quantitative next-input closure. C15 remains open and no
additional completion points are supported.

## Longitudinal phases and periodicity

For a periodic profile, the actual direction-1 mean separates into the
root-to-root longitudinal phase and exactly the mean in equation (3) of the
reviewed proof. The common longitudinal phase is independent of both
longitudinal and transverse path offsets because the direction-1 connector
angles telescope. Its polar phase is matched by prescribing the sum of the
three fine longitudinal angles in each block. Assigning one third of that
sum to each link is a periodic realization for every sequence of prescribed
block sums.

There is no requirement that the total prescribed sum vanish: such a
requirement would discard the original harmonic holonomy. Starting at the
terminal zero longitudinal angle and repeating this construction backwards
at every level gives an actual full compact history. The construction is
real analytic near zero, where all means in (3) have positive real part.
Every chosen longitudinal link depends only on the longitudinal coordinate
and commutes with the transverse profile. Its contribution to every
plaquette is therefore zero.

## Exact example showing why the holonomy is necessary

At the first step, take terminal profile

\[
y=(1,2,3).
\]

Solving the scalar quadratic equations independently gives the incoming
linear profile

\[
y_0=\left(
\frac{61}{96},\frac{29}{48},\frac{29}{48},
\frac{61}{96},\frac23,\frac{67}{96},
\frac{35}{48},\frac{35}{48},\frac{67}{96}
\right).
\]

For each of the three blocks, twice the argument of the factor in (3) is

\[
2\operatorname{Im}\log\left[
\frac19\sum_{r_1,r_2=0}^{2}
\exp\left(
\frac{it r_2}{2}
[y_0(3X+r_1)-y_0(3X+3+r_1)]
\right)\right].
\]

Its linear coefficient sums to zero over the three blocks. Its three cubic
coefficients are exactly

\[
\frac{55}{5308416},\qquad
\frac{55}{5308416},\qquad
-\frac{43}{10616832},
\]

and hence their sum is

\[
\frac{59}{3538944}\ne0.
\]

The total fine longitudinal angle must therefore have cubic coefficient

\[
-\frac{59}{3538944}.
\]

This value is unchanged by the cubic correction to the stationary scalar
profile: the contribution of that correction enters the linear phase
functional, whose sum telescopes for every periodic profile. Pure gauge
longitudinal differences alone cannot realize this example. The theorem's
retained physical flat holonomy realizes it without extra curvature or
extra transition cost.

`verify_longitudinal_holonomy.py` performs the independent exact nine-variable
linear solve and computes the cubic phases from the logarithm of the actual
nine-term mean. It does not import the author's scalar replay. The command
actually run was

```sh
python3 -I -B verify_longitudinal_holonomy.py
```

It passed under SymPy 1.14.0; the output is recorded in
`longitudinal_holonomy_certificate.json`.

## Full first variation and compact minimum

Every matched polar direction-1 transition is a smooth nonnegative function
at its zero, so its derivative with respect to every incoming and outgoing
link vanishes. The same holds in directions 0 and 3.

For a direction-2 transition, its individual-path derivative weight depends
on the longitudinal coarse root and longitudinal offset alone. The initial
connector and the terminal connector have opposite signs. Translating the
outgoing root by a coarse direction-2 step pairs their occurrences with
equal weights. This cancels connector derivatives for each individual
varied fine link, including links outside the scalar family. The remaining
straight triple pieces have precisely the factor `1/27` compared with the
incoming scalar derivative. Outgoing-link derivatives have the scalar
coefficient directly. Those factors match the transverse multiplicities
`27^(j-i)` at all levels.

The Wilson direction-1 force cancels between adjacent transverse
plaquettes, and its direction-2 force is the scalar Wilson force.
Every other Wilson force vanishes. Perpendicular color variations have
zero scalar and Cartan components when differentiated through a Cartan
word; their traces paired with the Cartan plaquettes and means are zero.
Thus the full original Euler equations hold, with no removed field
direction.

After the established forest change of coordinates, the pinned coercivity
bound at terminal identity makes the zero history unique and its finite
Hessian positive. Compactness puts every global minimizer near that history
when the terminal amplitude is sufficiently small. Analyticity and the
finite-dimensional implicit-function theorem give one stationary point
there. The scalar Hessian is positive with terminal profile fixed, and
the recursively constructed lift tends to zero. It is therefore the unique
full stationary point and the compact global minimum in that neighborhood.

## Additional exact linear bound; no nonlinear uniformity inferred

The linear minimizing lift also has a useful uniform maximum-norm bound.
Using the already defined `A_i^{lin}` and `K_i`, its three incoming entries
satisfy

\[
\begin{split}
3y_{i-1}(3X)={}&
\frac{A_{i-1}^{\rm lin}}{9A_i^{\rm lin}}y_i(X)
+K_i\left[
\left(\frac23-\frac{A_{i-1}^{\rm lin}}{9A_i^{\rm lin}}\right)y_i
+\frac13y_i(\cdot-1)\right]_X,\\
3y_{i-1}(3X+1)={}&
\frac{A_{i-1}^{\rm lin}}{9A_i^{\rm lin}}y_i(X)
+K_i\left[
\left(\frac79-\frac{A_{i-1}^{\rm lin}}{9A_i^{\rm lin}}\right)y_i
+\frac{y_i(\cdot-1)+y_i(\cdot+1)}9\right]_X,\\
3y_{i-1}(3X+2)={}&
\frac{A_{i-1}^{\rm lin}}{9A_i^{\rm lin}}y_i(X)
+K_i\left[
\left(\frac23-\frac{A_{i-1}^{\rm lin}}{9A_i^{\rm lin}}\right)y_i
+\frac13y_i(\cdot+1)\right]_X.
\end{split}
\]

These identities follow from residual formula (3),
`A_i^{lin}=23/27+A_(i-1)^{lin}/9`, and
`K_i L=(I-K_i)/A_i^{lin}`. The displayed weights are nonnegative since

\[
0\le\frac{A_{i-1}^{\rm lin}}{9A_i^{\rm lin}}
=\frac{9^{i-1}-1}{9^i-1}<\frac19.
\]

Each row has total weight one before the factor three. Positivity and unit
mass of `K_i` therefore prove exactly

\[
\|y_{i-1}\|_\infty\le\frac13\|y_i\|_\infty,
\qquad
\|y_i\|_\infty\le3^{i-j}\|y_j\|_\infty.
\]

This is a bound for the linear stationary history. It does not alone provide
a depth-uniform nonlinear implicit-function theorem.
