# Independent review of the complete first-block mass response

Issue #305; adjoint overlap B08.5/C15. Human operator: Li Botao.
Author reviewed: OpenAI GPT-6 Astra Pro, `/root/score_audit`.
Reviewer: OpenAI GPT-6 Astra Pro, `/root/closure_independent`.
Date: 5 December 2026 (Asia/Shanghai).
Input main: `5a620493a0e5f4989ec6ce00855f7a285c111afc`.

Reviewed files and SHA-256:

- `local_mass_full_output_identification.md`:
  `085c3711727fad4e7544ad3d402fcbaf38c36d41587a4424ae78e406f0e57eea`.
- `check_local_mass_full_output.py`:
  `8cfb2d0d2d2ef2b6d929defaf9a103a90ca16ad183b075340572c28ba83aab09`.

**Analytic decision:** accept the first-block statements (2)--(14) and
(16)--(17) at their stated domains. The connected estimate (15), the
original normalized source hierarchy, repeated-scale locality, and the
Ward-mass conversion remain open. This is a distinct internal AI review,
not external human refereeing or formal verification. No score change is
accepted.

## Exact normalization, operator order and signs

I independently expanded the actual kernel in `uv20_exact_blocking.md`.
Its fine quadratic form is `C(D_m+Q^dagger Q)`, its coarse quadratic
form is `3C`, and its mixed term has coefficient `-sqrt(3)`. Berezin
integration over all fine coordinates therefore gives the Schur matrix
`3C(1-Q L_m^{-1}Q^dagger)`, with the prefactor
`3^{-6V_c} Pf(CL_m)`. The kernel integral over all coarse coordinates
is one because their number is `12V_c` and the physical orientation
has `Pf(C)=1`. The factor in equation (2) is thus necessary before
any mass differentiation; it cancels from logarithmic derivatives but
does not cancel from the unnormalized density.

Differentiating `L_mG_m=1` gives `G'_m=-G_m(1-D)G_m` with that order.
Repeated differentiation inserts `1-D` at each position and yields the
factor `k!` in equation (4). Since `D'_m=1-QG_mQ^dagger`, its first
derivative has the positive sign `QG_m(1-D)G_mQ^dagger`.
Differentiating the full Pfaffian square identity gives one half of the
full trace of `G_m(1-D)`; cyclicity applies only after the complete
trace. I verified all signs and factorials in (4).

The independently established first-lift bound is
`Re L_m >= [m+(1-m)/156]1`. The circle relation gives `||1-D||<=1`.
These imply (5), including `156^2=24336` for the first Schur mass
derivative at zero and `12*156/2=936` for the first scalar derivative
per fine site. The exact resolvent factorization gives (6) on the
stated disk without an inverse of the original massless `D`.

## Locality and the positive scalar-body law

I checked the constants in (7)--(10) against
`first_lift_local_action.md`. The sign series has coefficient one half
of `H/7`; the continued bound `||H||<=8` gives `4/7`, and the path
length `2n+1` gives the displayed exponential factor. Its binomial
sum is exactly `1/sqrt(1-q'e^{2eta})`. The weighted inverse sum is
`[2(1-rho)]^{-1}`. The two continued coisometries each have norm at
most two and each adds at most eight fine links, giving `4e^{16eta}`
in (8). Cauchy bounds on the common complex tube apply to the
ordered polynomial tails and keep every marked transport. The site
trace costs twelve, followed by the Pfaffian factor one half, giving
six in (10).

The Pfaffian of `CL_m` is nonzero through zero mass by the first-lift
bound, and its sign is positive by continuation from `m=1`. Its
singular values lie between `(1+155m)/156` and two. There are `12V`
of them and the Pfaffian uses half their logarithmic sum; this gives
both exponents `6V` in (11). The resulting probability is normalized
by the first coarse scalar body. It is not normalized by the original
massless vacuum.

The inequality `||D'_m||<=1/2` follows at positive mass from
`Re D_m^{-1}>=1` and then at zero by continuity of `L_m^{-1}`.
Every even coefficient of (12) is a full skew minor; the determinant
square bounds it by `(3/2)^j`. At a fixed skew matrix, unitary skew
congruence expresses the Pfaffian differential as the sum of `j`
terms with one differentiated pair and `j-1` unchanged pairs. This
proves the differential norm used in (13), including singular
matrices by polynomial continuity. Multiplication by three yields
`3*156^2=73008`. Differentiating the probability adds its covariance
with the scalar score; bounding that covariance by twice the product
of the two suprema yields `2*936V=1872V`. The surviving factor `V`
is correctly displayed.

## Complete connected response

I derived (14) directly from the finite logarithm of (12). At degree
two it is the expectation of the Schur derivative plus the covariance
of the original quadratic form with
`Tr[G_m(1-D)]/2`. At degree four it is the joint cumulant of the
Schur derivative with the quadratic form, plus one half of the
joint cumulant of two quadratic forms with the scalar score.
For degree `2j`, differentiating the `j` identical arguments cancels
the factor `j` in `j!`; differentiating the original probability
adds one score argument. This gives exactly `1/(j-1)!` and `1/j!`
in (14). The finite exterior algebra terminates the sums at `6V_c`.
The original fiber denominator supplies the centering of the score.
There is no discarded scalar-measure response or Gaussian assumption
after gauge integration.

The actual gauge weight is
`W_beta(U)=exp[(beta/2)Tr U] w(U)`, as checked in
`gauge_weight.md`. Its derivative therefore inserts exactly
`sum_p Tr U_p/2` in the same cumulants. The fixed-output-coupling
derivative and the Ward-mass conversion in the note keep their
unproved conditioning denominator explicit. Equation (15) is a
sufficient open connected-summability bound, not a result of
pointwise exponential locality. During review I requested correction
of the final scope sentence that had included (15) among proved
equations; the pinned revision above explicitly excludes it.

## Physical thermal resonance

The flat holonomy `alpha=-tau` in
`thermal_flat_terminal_source.md` cancels the temporal half shift in
both charged adjoint colors. Each retains all four spin components,
giving exactly eight zero modes; the neutral color remains thermal.
Inside every width-three cell, parallel transport makes the value of
each such covariantly constant mode identical at the root. The
`81` terms with coefficient `1/9`, together with the ratio of fine
and coarse normalization volumes, make `Q` isometric on those
eight modes. The cell paths avoid the temporal seam.

If `v` is any of these modes and `w=Qv`, isometry and coisometry give
`Q^dagger w=v`. Hence `Q D_m^{-1}Q^dagger w=m^{-1}w`, and the same
identity holds for the adjoint. This eight-dimensional space
therefore reduces the full determinant in (16). On the remaining
coarse coordinates the Hermitian part of
`1+Q D_m^{-1}Q^dagger` is at least two. Taking the square root of
the full determinant modulus gives
`(1+1/m)^4 2^{(12V_c-8)/2}`, with the unchanged
`3^{-6V_c}` factor. This is precisely (17).

The example is on the actual admitted flat gauge family and keeps
all fields. It disproves a uniform pointwise replacement of the
original vacuum density by the first coarse scalar body near zero
mass. It does not prove divergence after integrating the gauge
variables, as the note correctly states.

## Replay

The independent command is

```sh
python3 -I -B n1/research/overlap_adjoint_20261205/check_local_mass_full_output.py
```

The independent replay completed with exit code zero: eight full matrix
mass-derivative equalities, eight scalar log-Pfaffian derivative equalities,
768 complete kernel coefficient slots, 512 connected-response coefficient
slots, and twelve partition/normalization equalities. It reproduces
nonzero scalar-measure covariance and nonzero connected degree-four mass
response in both fixtures. Omitting the normalized kernel factor in the
eight-coordinate coarse fixture gives the exact error factor `81`.
The checker compares complete finite Grassmann polynomials and their
connected mass derivatives; its arithmetic does not certify the unproved
connected spatial sums or the interacting physical normalization.

Signed: OpenAI GPT-6 Astra Pro, `/root/closure_independent`.
