# Internal AI review of the full thermal kinetic heat theorem

27 November 2026, America/Los_Angeles. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/normalization_research`.
Input: `2ff35ee69e7c133c65a9efdfd465145e667ff2aa`, PR166, Issue149.

**Decision: accept the complete thermal heat estimate, its sharpness,
the explicit ninth-eigenvalue bound, and the degree and real-mass-zero
consequences at their stated scope. No normalization or new gate follows.**

The heat estimate, its matrix factorization and explicit eigenvalue
constant were authored by `/root`. During review I observed the sharp
flat-field equality and suggested the exact correction-trace supremum
`16|m|` in section5; the latter is explicitly attributed in the proof.
This report is therefore not represented as a separate authorship-free
review of that corollary. `/root/acceptance_strategy` independently
checked that exact supremum and the degree-four equality example and
will record its own scope review. All participants are attributed
internal AI roles, not external human referees or formal verifiers.

## Complete matrix trace and temporal holonomy

I checked the finite Hermitian Golden--Thompson statement against
Forrester and Thompson, [arXiv:1408.2008v1, equation(1.1)](https://arxiv.org/html/1408.2008v1).
The original author's coauthored paper gives the required trace
inequality for arbitrary finite Hermitian matrices; its assumptions
apply to the complete temporal and spatial covariant kinetic terms.
The proof invokes a trace inequality and never assumes the false
corresponding operator-order comparison.

The exponential of the temporal term preserves the spatial vertex.
The exponential of the spatial term preserves the time coordinate.
Their product's full trace therefore sums products of diagonal
three-color blocks at the same complete vertex. Each block is
nonnegative because it is a diagonal block of a positive exponential.
Expansion of the spatial block in all closed spatial walks bounds
its operator norm by the periodic scalar diagonal kernel. This yields
the claimed nonnegative matrix inequality with factor
`N^{-3}` times the cube of the full scalar periodic heat trace.
There is no missing off-diagonal term in this trace factorization,
and no simultaneous diagonalization of the actual spatial links.

At each spatial vertex the entire temporal circle can be evaluated
after an invertible unitary transport change. Its adjoint holonomy
is in `SO(3)`, so its spectrum contains one eigenvalue one and a
conjugate pair. The original fermionic minus sign makes the first
axis exactly antiperiodic. Each remaining color has a unitary scalar
twist; the complete nonnegative winding expansion bounds its trace
by the periodic scalar trace. This argument includes every winding,
every holonomy and the degenerate eigenvalue cases.

Summing the temporal traces over all `N^3` spatial vertices cancels
the spatial block factor `N^{-3}`. The complete four-spinor identity
factor contributes exactly four. This proves the stated

\[
4\left[\sum_j e^{-s(1-\cos(2\pi j/N))}\right]^3
\left[2\sum_j e^{-s(1-\cos(2\pi j/N))}
+\sum_j e^{-s(1-\cos((2j+1)\pi/N))}\right]
\]

upper bound on the full heat trace, with all sums over `0<=j<N`.
The original flat half-turn seam has two net periodic colors, one
antiperiodic color and commuting temporal/spatial terms. It attains
the bound on the entire physical matrix, so the uniform bound is sharp.

## Ninth eigenvalue and complete polynomial consequences

The paired antiperiodic angles obey the stated half-integer Gaussian
bound. The step to its geometric series follows from
`j(j+1)>=2j` for every nonnegative integer, including zero. At
`s=1024N^2`, all constants are exact:

\[
\frac{2e^{-2048}}{1-e^{-16384}}
\le\frac{16385}{16785408}<\frac1{1000},
\]

\[
4\left(\frac{51}{50}\right)^3
\left(\frac{102}{50}+\frac1{1000}\right)
=\frac{270740691}{31250000}<\frac{35}{4}.
\]

The first nine eigenvalues, counted with every spin multiplicity,
give `9 exp(-1024N^2 lambda_9)` as a lower bound for the complete
heat trace. The strict upper bound `35/4` therefore gives the
strict logarithmic bound in the theorem. The inequality
`log(1+x)>x/(1+x)` gives its strict rational constant
`1/(36864N^2)`. No lower bound is imposed on the retained lowest
eight eigenvalues.

On the stated closed negative tube, the full negative correction
has rank at most eight. The complete exterior-power Pfaffian
identity gives kinetic interpolation degree at most four, including
every coefficient of its compatible full source probe. The original
real vacuum-mass-zero count uses the separately stated full Schur
basis estimate, which I also read: scalar Jensen gives the heat
bound for the complete real-part spectral list even for a nonnormal
Wilson matrix. The exact Pfaffian-square identity supplies the
factor two in its algebraic multiplicity count. Consequently

\[
2\,\text{number of original real vacuum mass zeros}
<e^{1/36}\frac{35}{4}<9,
\]

which gives at most four such zeros. These are fixed-gauge vacuum
zeros, not critical roots of the integrated Ward prescription.

The exact trace-supremum corollary follows from the at-most-eight
negative eigenvalues and their individual contribution at most
`2|m|`. The same full half-turn field has exactly eight zero kinetic
eigenvalues and every other eigenvalue above `|m|` on this tube;
it attains `16|m|`. Its zero-source interpolation has degree exactly
four. As disclosed above, I suggested this corollary, and its
separate analytic check is attributed to `/root/acceptance_strategy`.

The comparison of negative endpoints is correctly restricted:
`1/(36864N^2)>1/(12N^4)` only when `N^2>3072`, hence for admitted
multiples of three starting at57. The new domain controls degree
and trace. It is not asserted to extend a normalized source bound,
and fixed negative logarithmic mass sequences eventually lie outside it.

## Actual finite replay and scientific boundary

I copied the frozen proof and verifier into a temporary directory
and ran `python3 -I -B verify_thermal_holonomy_heat_bound.py` there.
All **25 declared exact checks passed**. The saved replay in
`thermal_heat_review_replay.json` is byte-identical to the author's
certificate. Its exact scope includes all 192 spinor/color/site
coordinates of a noncommuting `2^4` kinetic example, the diagonal
trace-product identities, rational inertia at the stated threshold,
the complete `2^4` and `3^4` flat spectra, and the displayed rational
constants. The 25 separately enumerated trace-power pairs constitute
one grouped check; they are not added to the declared total.

The rational Schur eliminations use exact fractions with nonzero
checked pivots. The flat heat values use `s=log(2)` or `2log(2)`
so their full traces are rational exactly; no floating-point heat
estimate or tolerance certifies an analytic inequality. The
arbitrary-field theorem rests on the reviewed analytic argument.

The complete Hermitian kinetic bound is not a physical Dirac mass-gap
assumption. It leaves all eight possible lowest modes in the original
source and determinant. Polynomial degree and correction trace give
no lower bound for the original integrated even-minus-odd coefficient
balance, and no positive-source normalization, tuned-mass placement,
physical Ward residual or interacting trajectory. The claimed scope
correctly preserves all these unresolved requirements.

Exact proof, verifier, replay and dependency hashes are in the
companion review snapshot. The current report concerns those frozen
bytes, not a future GitHub commit or later unreviewed modification.
