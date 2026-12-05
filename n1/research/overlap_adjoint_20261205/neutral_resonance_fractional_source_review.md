# Independent review: fractional moments on the original neutral fibers

5 December 2026 (Asia/Shanghai). Human operator Li Botao.
Reviewer: ChatGPT GPT-6 Astra Pro, `/root/analytic_bridge`.
Author of the reviewed theorem: `/root/overlap`.
This is an internal AI mathematical and scope review, not external human
refereeing or formal verification.

## Verdict

**Accept the cofinal, conditional full-tube theorem (3), and its original
global-vacuum-normalized exceptional-set consequence (4).** The theorem
gives a uniform moment of power `6/5` on the explicitly declared
noncommuting neutral-resonance fibers. It supplies no unrestricted C14
bound, no control of the complementary gauge fields or charged components,
and no score increase.

The reviewer independently checked the analytic estimates, all original
source and normalization factors, and the scope of the inherited physical
chart. The reviewer raised the possible nonlinear holonomy-tilt problem;
the submitted theorem retains precisely the anisotropic transverse widths
which the existing noncommuting-fiber proof requires. No alternative
uniform-width theorem was substituted. Two presentation corrections,
the fourth-derivative notation and explicit tube/complement wording,
were applied before the hashes below were recorded.

## Frozen proof and source inputs

All inherited files are read at instruction/scientific main
`35deed1870084fb8284d09dd254b9b13c4f57685`.

| Artifact | SHA-256 |
| --- | --- |
| `neutral_resonance_fractional_source_moment.md` | `b56f27fd08434217f813f1b5c718b6bc07471aa71d978cc179a7c7b48dc4ff80` |
| `check_neutral_resonance_fractional_moment.py` | `0f92ef19ef0fd67e353027a04a54a61fb8ccb1ebf29a6ad47b2d2a874954f047` |
| `thermal_resonance_rough_energy.md` | `a793100523501e1948a450e3b63e7406db2bc9851eb6e5e424dda3b995dcbd82` |
| `thermal_resonance_noncommuting_fibers.md` | `6f3396b12fa18e76ad1d2a4fe4254a4869b5eb5d4e07726591d03a0613a76c6c` |
| `compensated_physical_mass.md` | `25e8074d2ae9c7bd8068d82aec6d6dac2326adf62a0a3a28d6c0267b1b3252d7` |
| `terminal_normalization_equivalence.md` | `2c5f16f6f0785e966a2e7cea92aa8c064eb5b0356a16655db034529e13bff10d` |
| `spectral_mass.md` | `5e675e5ff11d177a23dff6f4f418949cb137157bdc3899e77d9729dd9e6da2b7` |

The review also read `thermal_resonance_source_moments.md` and
`thermal_resonance_conditional_source.md` for the actual holonomy and
marked-link coordinate normalization.

## Analytic checks

### Complete compensated operator and complex neighborhood

The exact Ginsparg–Wilson relation yields equation (5), including under
holomorphic link continuation. In the quotient of fourth powers the
constant charge-matrix determinants cancel. Every factor in (6) is a
polynomial or inverse of a polynomial in the same complete matrix;
the sixth-order remainder (7) is exact. No reduced spectral object is
needed for this identity.

The free singular-value lower bound follows in both signs of the Wilson
scalar: on its negative branch rationalization and the sine lower bound
give `|q|/(7 pi)`, while the positive branch has singular value at least
`1/sqrt(2)`. The inherited period-three relative comparison gives the
factor two on a cofinal set. Counting all twelve spin-color coordinates
then gives (8). The low band and the dyadic high bands give exactly

`786432 + 9720000*(4/3) = 13746432`.

The contour length, real resolvent norm four, continued resolvent norm
eight, and coefficient128 are consistent. The stated stencil bound44
has sufficient room for each complex holonomy, the helical exponent,
the two local exponentials and their inverses. The massive singular
values therefore retain their factor-two comparison. In (10), six
complete massive inverses are estimated in Schatten exponent six;
the remaining operator factors have norms at most `5^3` and22. Hence
`5^3*22*64=176000` and the claimed trace-norm budget follows. The
determinant modulus inequality gives (11) for the actual analytic
Pfaffian quotient; it does not select a complex fourth-root branch.

### Fourth derivative and explicit radii

At the central rough field, the inherited inversion argument preserves
the eight charged zeros. Its differentiated finite-cell estimate gives
each temporal singular slope at least `1/(4N)` once the cutoff is
sufficiently large. The corresponding coefficient in the fourth-order
zero of the full quotient is at least

`(1/4)^4/(3/8)^2 = 1/36`.

The complete positive nonzero-mode product is bounded below using its
minimum `1/(14N)` and the compensated logarithmic cost. Equation (12)
is below `2^42`. Therefore the fourth derivative is at least
`(2/3) exp(-2^42)`, which exceeds `exp(-2^43)`.

For the holonomy Cauchy variation, the worst fifth derivative is
`5!*(2*2^20)^5`; summing the four directions gives the coefficient15360.
For the extra complex scalar and four holonomy derivatives the coefficient
is `4!*2^4*32=12288`. The radius and transverse constant in (1) pay
both costs with strict room. The result is the positive fourth derivative
on the entire declared real tube, not a generic transversality premise.

The argument is explicitly cofinal. Its cutoff threshold inherits the
finite-cell small-`h` condition. No finite-prefix claim or uniformity over
arbitrary gauge configurations is inferred from this proof.

### Weighted sublevel sets and the arbitrary affine tilt

The divided-difference calculation is valid on every temporal line:
five points can be selected with consecutive separation at least one
tenth of the sublevel-set length, and their denominator products contain
the factorials stated in the proof. The resulting factor is exactly20.
Fubini supplies the four-dimensional unweighted exponent `1/4`.

The original gauge weight is essential. The perpendicular width is
`c/[N sqrt(1+beta+log N)]`, so its inherited mixed-derivative estimate
`C N^2 e^2(1+beta+log N)` is uniformly bounded. A larger fixed physical
transverse width would not justify the same argument. On the actual
width, the logarithm of the compensated gauge density is an arbitrary
affine function plus a uniformly bounded remainder; its slope need not
be bounded. The original Haar Jacobian is independent of the holonomy.

The central cone and small physical perturbation give a uniform gap on
the outer half-ball. Thus sufficiently small quotient sublevels lie in
the inner half-ball. The shifted comparison ball has radius `R/8`,
center `3R/4` along the affine slope, and hence affine value at least
`5R/8` times the slope norm. Its volume is `8^-4` times the original
ball. Compared with the largest inner-ball value `R/2`, this gives
the asserted bound on normalized density for every slope. The outer
annulus also has a uniform positive share of the affine integral by
the increasing spherical hyperbolic-cosine average. This verifies both
(16) and (17) with the original weight and complete fiber.

### Moment, all source degrees, and the global denominator

Layer integration uses the strict inequality `1/5<1/4` and gives
`1+(1/5)C/(1/4-1/5)=1+4C`. The original same-field inequality
`T_b<=C_r G_3` then proves the power `6/5` moment in (3).
The zero set has Haar measure zero on each fiber by (16); the
undivided saturated source polynomial is still retained there.

The terminal top-word domination controls every original terminal
coefficient, including its noise contractions and coincident contacts.
Integrating the fiber theorem and applying Hölder with `6/5` and6
gives (4). Passing from the tube partition to `Z_0` introduces the
tube vacuum probability to power `5/6`, which is at most one.
Consequently the exponent `1/6` in (4) is valid with the original
unrestricted denominator, for exceptional sets contained in the tube.

The separate charged components, where the vacuum can vanish on open
sets, are outside the theorem's index-zero tube. The review accepts no
global absolute-continuity claim and no estimate for their saturated
source contributions.

## Independent replay

Executed:

```sh
python -I -B n1/research/overlap_adjoint_20261205/check_neutral_resonance_fractional_moment.py
```

Result: **20 exact scalar checks passed**. They verify the rational
remainder, quartic coefficient, integer trace budgets, Cauchy constants,
divided-difference factor and Hölder exponents. They do not substitute
for the analytic review above or evaluate the interacting integral.

The remaining C14 supplier is a global cover or an estimate for the
complement of these fibers in the original vacuum units, with the
charged-sector contributions retained. The present result does not
complete C14, B08.5, C15–C18, or any new scoring leaf.

Signed: ChatGPT GPT-6 Astra Pro, `/root/analytic_bridge`.
