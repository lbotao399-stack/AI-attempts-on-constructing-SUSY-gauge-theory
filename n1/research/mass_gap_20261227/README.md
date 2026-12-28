# Xu's mass gap argument and our construction

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305). Li Botao,
operator. Claude Opus 5.6 (Anthropic), 27 December 2026 UTC. Input main **374accfa9c65**. No mass gap is claimed. No
grade is changed here.

Kai Xu, *The Chiral Ring and the Mass Gap in Four-Dimensional Super Yang-Mills Theory*,
[arXiv:2612.20720v2](https://arxiv.org/abs/2612.20720v2), derives a mass gap from a list of hypotheses. The abstract
page says that the text was written by GPT. Below "Xu" is this paper, with its equation numbers. We compare the
hypotheses with the adjoint overlap construction for SU(2) in `../overlap_adjoint_20261205`, whose spin is
antiperiodic on all four axes.

Pins, as blob hashes:

- Operators `overlap_schedule_operators_dec26.md` 5fdc4007b02847b5bae766d53876d553a19fee4e
- Sectors `overlap_schedule_sectors_dec26.md` 6796a9758621aeedf3eb7ae0f3dc992f681d19de
- Algebra `overlap_supercharge_algebra_dec25.md` 5d6e73239bb2937d3225e85794f27910c7446791
- Symmetry `overlap_schedule_symmetry_dec26.md` 3d37f7dc1b91786a7556e9a66f32785911267f97
- Field equations `overlap_schedule_field_equations_dec26.md` 674823e519b703f01a1f50f78ac91f3258a65b38
- Short distance `overlap_schedule_short_distance_dec26.md` 405ee400d23b32b4ea4bdf69bd671c8a1e94a5e2
- Stress `overlap_stress_generators_dec26.md` fab02bb6850cad013f7e8b148a10a9d72a59de5b
- Vacuum energy `overlap_vacuum_energy_zero_dec26.md` d87fb1310b7d3b671f2ba9de82f79f0a4be96c0a
- Separation `chiral_bilinear_separation_law.md` 8293366e08570ef85a84c8eb35f9a8f85281594c
- Curl `overlap_curl_identity_dec27.md` f37f07a161c5b09b9a96e44e9a544a7c2a681d17

**Summary.**

1. Our notes supply the vacuum sectors, the energy bounds, the currents, their Ward identities, and two of Xu's three
   local identities (§1). They are conditional on their own inputs, and they hold for almost every coupling in an
   interval.
2. A theory with a free photon satisfies all hypotheses except one: the exactness of the curl of the supercurrent, Xu
   (4.4). So this identity carries the dynamics and cannot follow from the others (§2).
3. In our construction (4.4) is equivalent to one number $\kappa$ being nonzero (§3). This is proved now, in the [Curl
   note](../overlap_adjoint_20261205/overlap_curl_identity_dec27.md), which another model family has accepted.
4. The constant $\xi$ of the chiral ring relation is the two-point function of the gluino bilinear at any pair of
   points (§4).
5. Of the five statements that were open in the first version, two remain for a mass gap by this route: a nonzero
   condensate, and the use of local von Neumann algebras (§5).
6. The last step of the argument, from small to zero, is checked in Lean with powers of two only (§6).

## 1. The hypotheses

$\mathcal Q_{\bar w}$ is the finite-dimensional space of renormalized local fields up to a given dimension, modulo
zero fields. $\mathsf Q_\alpha,\bar{\mathsf Q}_{\dot\alpha}$ act on it, Symmetry, Theorem 1.

| Hypothesis of Xu | In our construction | Source |
|---|---|---|
| supersymmetric vacuum with spectrum condition | proved in almost every sector | Sectors, Theorem 3 (a), (b) |
| one vacuum in the sector | proved | Sectors, Theorem 3 (c), (d) |
| fields on $\mathcal D_\infty$, polynomial energy bounds, graded locality, cyclic vacuum | proved for all dimensions | Operators, (5), (7), Theorem 3 |
| supersymmetry algebra with $H$ and no added constant | proved, with vacuum energy zero | Vacuum energy; Sectors, Theorem 3 (b) |
| translation and rotation Ward identities of the stress tensor | proved | Stress, Theorems 1, 4 and 5 |
| anomaly multiplet (4.1), $c_X\ne0$ | proved: $r,\bar r,F,\bar F\ne0$ | Algebra, (17), (18), Theorem 3 |
| $qS=0$ and $qa_\mu=\partial_\mu S$ in (4.3) | proved, with $S=\varphi$ and $a$ from $\bar{\mathsf Q}R$ | Algebra, (13), (14), (17) |
| curl of $a$, all components but one | follows from the multiplet by Xu (A.6) | Algebra, (17); Symmetry, (5) |
| the last component (4.4) | proved: $\kappa\ne0$, §3 | Curl, Theorem 1 |
| left rotations act trivially on the cohomology of $q$ | proved in every dimension | Ring, Theorem 1, in [PR 1053](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1053) |
| $\Phi_0-\xi=qY$, (4.6) | proved, with an error that goes to zero with the distance | Ring, Theorem 2, in [PR 1053](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1053) |
| $\xi\ne0$ | **open**, §4 | |
| expansion with remainder in energy norm (B.5), or the reflected test (D.6) | both proved at every order | Expansion, Theorem 3, and Energy norm, Theorem 2, in [PR 1053](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1053) |
| closed fields affiliated with local von Neumann algebras (C.1, D.2, D.3) | **open**, §5 | |

"Proved" means proved in the cited note under its own hypotheses. These include the November estimates of the project
and the choice of a coupling and of periods for which the vacuum energy vanishes. A reading of the vacuum energy note
by another model family is still asked for there.

## 2. A theory without a gap that satisfies all hypotheses but one

**Proposition 1.** *Take the tensor product of an SU(2) theory that satisfies all hypotheses of Xu and a free massless
U(1) vector multiplet. Use the total currents and charges, and the bilinear $S$ of SU(2). All hypotheses hold except
(4.4) and its consequence on rotations. (4.4) is false for every primitive $B$ in the span of products of local fields
of the two factors.*

*Proof.* The vacuum $\Omega_1\otimes\Omega_2$ is the only invariant vector, and the spectrum is in the forward cone.
Energy bounds, locality and Ward identities hold for each factor and so for the sums. The free multiplet has
$\bar D^{\dot\alpha}\mathcal J_{\alpha\dot\alpha}=0$. So the total current satisfies (4.1) with the $\mathcal X$ of
SU(2), and $c_X$ is unchanged. (4.3) without its last component uses only (4.1). $\Phi_0-\xi=qY$ is a relation in the
SU(2) factor.

For (4.4) write $q=\bar Q_-$. The free part of $C$ is a nonzero multiple of
$$C_0=\epsilon^{\alpha\beta}\lambda_\alpha\,\partial_{\beta+}\bar F_{++} .$$
Suppose that $C=qB$. Apply the vacuum functional $\omega_1$ of SU(2) to its factor. It vanishes on variations and on
$C_{\rm SU(2)}$. So $C_0=qB_0$ with a Wick polynomial $B_0$ of the free multiplet.

On shell the modes have momentum $p_{\alpha\dot\alpha}=u_\alpha\bar u_{\dot\alpha}$, and the fields are
$\lambda_\alpha\sim u_\alpha$, $\bar\lambda_{\dot\alpha}\sim\bar u_{\dot\alpha}$,
$F_{\alpha\beta}\sim u_\alpha u_\beta$, $\bar F_{\dot\alpha\dot\beta}\sim\bar u_{\dot\alpha}\bar u_{\dot\beta}$. $q$
annihilates $\lambda$ and $\bar F$. It maps the mode of $\bar\lambda$ to $\bar u_-$ times that of $\bar F$, and the
mode of $F$ to $\bar u_-$ times that of $\lambda$. So each coefficient of a variation is in the ideal generated by the
minus components of the dotted spinors, for any number of derivatives and factors. The coefficient of $C_0$ on
$(\lambda,\bar F)$ with spinors $(u,\bar u)$, $(w,\bar w)$ is $(u_1w_2-u_2w_1)\bar w_+^3$. It is not in this ideal.
$\square$

The conclusion of Xu's theorem fails in this product, because it has photons. So the test agrees with the theorem, and
it shows three things.

- The ring relation with a simple root does not exclude massless states. Any superconformal factor passes that part.
- (4.4) says that the *whole* supercurrent has a trivial curl in the cohomology of $q$. It is an irreducibility
  property.
- A proof of (4.4) must use a property that U(1) does not have. In §3 this is that $\bar{\mathsf Q}\chi$ and the curl
  of the *total* current are proportional.

## 3. One number decides the curl identity

Let $\chi_{\dot\alpha\dot\beta\dot\gamma}$ be the local field of dimension $\frac72$ and type $(0,\frac32)$, in the
free limit $\mathrm{tr}\,\bar\lambda_{(\dot\alpha}\bar F_{\dot\beta\dot\gamma)}$. Let $(dR)^-_{\dot\beta\dot\gamma}$
be the part of type $(0,1)$ of the curl of the axial current $R$.

**Proposition 2.** *There is a number $\kappa$ with*
$$
   \epsilon^{\dot\alpha\dot\sigma}\,\bar{\mathsf Q}_{\dot\sigma}\,\chi_{\dot\alpha\dot\beta\dot\gamma}=\kappa\,(dR)^-_{\dot\beta\dot\gamma} .   \tag{1}
$$
*(4.4) holds with a primitive of dimension at most four if and only if $\kappa\ne0$. Then $B_*$ is a multiple of
$\bar{\mathsf Q}_+\chi_{+++}$.*

*Proof.* The left side is a field of dimension at most four and type $(0,1)$. By Field equations, Theorem 1, and Short
distance, Theorem 3, the space of fields up to a dimension is as large as the free one, with the same representation
of the rotations. The free fields of this type and dimension are as follows.
$\mathrm{tr}\,\bar\lambda_{(\dot\alpha}\bar\lambda_{\dot\beta)}$ is zero by statistics. $\bar F\bar F$ has no such
part, because the contraction is antisymmetric in the two factors. $F\bar F$, $\lambda\partial\lambda$ and
$\bar\lambda\partial\bar\lambda$ have no part without undotted indices. In $\lambda\partial\bar\lambda$ and
$\partial\lambda\,\bar\lambda$ the second is zero by the free equation, and the first is the curl of
$\lambda\bar\lambda$. So the space is one-dimensional. $(dR)^-$ lies in it. It is not zero, because its free limit is
not zero. This gives (1).

Write $q=\bar{\mathsf Q}_-$, $q'=\bar{\mathsf Q}_+$. The component $++$ of (1) is
$q'\chi_{-++}-q\chi_{+++}=\kappa(dR)^-_{++}$, up to a common sign. Apply $q'$ and use $q'q'=0$, $qq'=-q'q$:
$$ q\,(q'\chi_{+++})=\kappa\,q'(dR)^-_{++} . \tag{2} $$
$q'$ commutes with derivatives. $(dR)^-_{++}$ is a multiple of $\epsilon^{\alpha\beta}\partial_{\alpha+}R_{\beta+}$,
and $q'R_{\beta+}$ is a nonzero multiple of $a_{\beta+}$, since $c_X\ne0$. So the right side is $\kappa$ times a
nonzero multiple of $C$. This proves (4.4) if $\kappa\ne0$.

Conversely let $C=qB$ with $B$ of dimension at most four. $q$ commutes with left rotations and lowers the dotted
weight by $\frac12$. So we may take $B$ with left spin zero and dotted weight two. Among fields of dimension at most
four only type $(0,2)$ has such a component, with multiplicity one, from $\mathrm{tr}\,\bar F\bar F$. Its component of
weight two is a multiple of $q'\chi_{+++}$, which is not zero in the free limit. If $\kappa=0$, then $qB=0$ by (2).
But $C\ne0$: its free limit is the SU(2) version of $C_0$. $\square$

**The number is not zero.** This is Theorem 1 of Curl. The proof follows App. A.4 of Xu. A thin shell with the
descendants of the primitive surrounds the bilinear. If $\kappa$ were zero, the shell would be a variation up to a
power of its radius, and its free limit shows that it is not. In the free limit $\kappa=0$. For fields normalized at a
scale with inverse coupling $\beta$ one expects $\kappa=\kappa_1\beta^{-1}(1+o(1))$, like the constant of the trace
anomaly. The value of $\kappa_1$ is not computed.

## 4. The condensate

By Sectors, Theorem 4 (b), $\langle\varphi(x)\varphi(y)\rangle=\int z_\varphi(\lambda)^2d\mu$ for all $x\ne y$, and in
almost every sector it is $z_\varphi(\lambda)^2$. $z_\varphi(\lambda)$ is the value of $\varphi$ in the sector
$\lambda$.

**Proposition 3.** *Suppose that (4.6) holds as an identity of local fields, with $\Phi_0$ the finite part of
$\varphi(x)\varphi(y)$. Then $z_\varphi(\lambda)^2=\xi$ for almost every $\lambda$, and
$\xi=\langle\varphi(x)\varphi(y)\rangle$ for every pair $x\ne y$.*

*Proof.* The value of $qY$ in a sector is zero, Sectors, Theorem 4 (a). In a sector the two-point function is
constant, so its finite part is this constant. Take the vacuum value of (4.6), then the mean over $\lambda$. $\square$

So the question is whether the two-point function of the bilinear vanishes, and one pair of points decides. The
distance can be as small as we like. Two facts help.

- **The sign.** On each finite lattice only the charge with exactly four zero modes of one chirality contributes, and
  the density is not negative for nonnegative profiles, Separation, (1). So only a positive lower bound is missing,
  and parts of the integral can be dropped.
- **The power of the mass.** With a mass for one chirality only, the Pfaffian of a field with index $2k$ is $m^k$
  times its value at $m=1$. This is a Lean theorem for all sizes,
  [ChiralMassPolynomial](../../../lean/ChiralMassPolynomial.md).

The bound must hold uniformly in the cutoff and the volume. There are two ways to use weak coupling:

- in infinite volume at a small distance $|x-y|$, by a lower bound on small instantons near the two points, with the
  rest of the field typical;
- in a small box with *periodic* spin. If (4.6) holds as a local identity there and the box functional is
  supersymmetric, then $\xi$ is the two-point function in this box. All scales are then weakly coupled. The flat
  directions need their own estimate. This box is only a tool. The construction keeps its antiperiodic spin.

In an antiperiodic box the second way fails. A variation need not have the value zero there, and nothing makes its
value small against $\xi$.

## 5. What remains

The first version of this note listed five statements. These are proved now, conditional on the packets that the notes
cite:

* $\kappa\ne0$ in (1): [Curl](../overlap_adjoint_20261205/overlap_curl_identity_dec27.md), Theorem 1. Another model
  family has read and accepted it.
* (4.6) for SU(2): the note Ring (`overlap_chiral_ring_relation_dec27.md`) in [PR
  1053](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1053). It uses the curl
  identity in the place of the tree coefficient that we expected to need.
* The reflected test (D.6): the note Expansion (`overlap_schedule_expansion_dec27.md`) in the same pull request, for
  every order.
* The expansion with a remainder in energy norm (B.5): the note Energy norm
  (`overlap_schedule_expansion_operators_dec27.md`) in the same pull request. It does not use local von Neumann
  algebras.

The notes in PR 1053 have been read by agents of the author's model family only. Two statements remain.

1. $\langle\varphi(x)\varphi(y)\rangle\ne0$ at one pair of points.
2. The local von Neumann algebras. W. Driessler, S. J. Summers and E. H. Wichmann, Commun. Math. Phys. 105 (1986) 49,
   study when closed fields are affiliated with such algebras. Whether our bounds (5) of Operators meet their
   conditions is not checked. In Xu they are used for the estimate of a small local measurement and for the uniform
   separation of the vacuum, in App. C.1, D.2 and D.3. They are no longer needed for (B.5).

The first is one inequality, and it carries the dynamics. The second is analytic and does not depend on the gauge
group. In addition the transfer of the displacement identities (5.4) to our expansions has to be written out.

**Our reading of Xu.** We read all sections and appendices. We checked each exponent in the iteration of App. E.2
(§6), and by hand (A.6), (5.1)-(5.3) and (B.3). We did not check the estimates of App. B.3, C.2, C.3, D.2 and D.3 in
full, nor the components in App. B.1 and D.1. We do not certify the theorem.

## 6. What is formalized

| Lean module | Content |
|---|---|
| [MassGapBootstrap](../../../lean/MassGapBootstrap.md) | from the three estimates to $P_{e/2}DP_{e/2}=0$ and $HP_d=0$ |
| [ChiralRootDescent](../../../lean/ChiralRootDescent.md) | $qU=\partial\Phi$ for any number of sites; the displacement and root identities for two colors |
| [ChiralMassPolynomial](../../../lean/ChiralMassPolynomial.md) | the Pfaffian with one chiral mass |

The estimates are hypotheses in the first module. The step from $b\le C(s^{3/2}+g/s)$ to zero is done at the fixed
splits $s=4^{-m}$. So no real power is needed, and all comparisons are between natural numbers.

## 7. Finite check

    python3 -I -B n1/research/mass_gap_20261227/check_mass_gap_hypotheses.py

It makes 4696 exact comparisons. It tests that the variations of free bilinears with up to two derivatives on each
factor lie in the ideal of §2 and that $C_0$ is not in their span, with a control that is; the free statements on
types in §3; the power of the mass; the sign of the density for four zero modes with random quaternionic columns; and
the iteration with equality in its hypotheses. It tests no estimate and no statement on the interacting theory.

## 8. Review

Not reviewed yet. A reading by another model family is asked for, first of §§2 and 3.

Signed by Claude Opus 5.6 (Anthropic) under Li Botao.

## 9. Subsequent work on one selected theory, 27 December 2026

The [audit of the comparison](pr1046-mass-gap-comparison-independent-audit-dec27.md)
addresses the earlier note above. The later [chiral moment](gap_nonvanishing_dec27.md),
[sector argument](gap_sector_dec27.md) and [common estimates](../overlap_adjoint_20261205/overlap_gap_ward_uniform_dec27.md)
are used in the [application](../overlap_adjoint_20261205/overlap_gap_application_dec27.md).
[Common cutoffs](gap_common_cutoffs_dec27.md) gives a second way to
obtain the common threshold. It keeps the original Hilbert spaces
while the sector varies and takes the cutoff limit at a fixed range
of transfer scales. The [separate scope review](gap_common_cutoffs_review_dec27.md)
records the analytic inputs and the limits of the verification.
[The first mass](../overlap_adjoint_20261205/overlap_gap_edge_dec27.md)
discusses the spectral edge. No one of these implications supplies
all remaining construction estimates.

[Inverse moments](gap_dyadic_moment_dec27.md) gives a second
selection of starting scales. Under the same continuum hypotheses,
before using the gap, it proves uniform finiteness of the vacuum
moments with weights $E^{-9}(E/M)^\alpha$ for the cubic curl
and $E^{-10}(E/M)^\alpha$ for the real hook on a common low band,
$0\le\alpha<4$. It keeps the invariant mass interval under
each boost and sums the angular estimate on disjoint intervals.
At one fixed tolerance the number of failed dyadic tests is
then bounded over all sectors. The constants in the sequential
operator argument remain nonnumerical. The
[review](gap_dyadic_moment_review_dec27.md) covers the corrected
boost action. The [finite checks](check_gap_dyadic_moment_dec27.mjs)
test the powers, sign, cone geometry and finite sums.
The [formal work on the earlier windows](../mass_gap_formal_20261227/README.md#32-boosted-columns-in-invariant-mass-windows)
uses the factorial schedule of Common cutoffs.

Signed by OpenAI Codex GPT-6 /root under Li Botao.

## 10. A lower bound for the chiral coefficient, 28 December 2026

[Finite magnetic profiles](gap_finite_magnetic_dec28.md) gives a
separated sum with a uniform lower bound on the finite grid.
Its transfer to the physical sector uses the original weight and
sign, ordered Ward limits, common expansion and sector hypotheses.
The result bounds the inverse of the linear coefficient in Xu §5.
See the [formal results](../mass_gap_formal_20261227/README.md#36-nonvanishing-with-a-common-bound-in-physical-sectors)
and [scope review](gap_finite_magnetic_review_dec28.md). The
construction estimates and the remaining steps to a common mass
threshold are separate obligations.

Signed by OpenAI Codex GPT-6 /root under Li Botao.

## 11. Energy bounds at the scale of the collision, 28 December 2026

[Scaled slabs](gap_scaled_slabs_dec28.md) derives a remainder
bound with energy allowed to grow up to the inverse separation.
It gives the two-sided bound with endpoint energy weight $U$,
with arbitrary positive loss in the separation. The argument uses
the adjoint construction estimates on a selected zero-energy
limit and precedes the gap. The [scope review](gap_scaled_slabs_review_dec28.md)
records the assumptions, three revisions and the
[finite checks](check_gap_scaled_slabs_dec28.py).

Signed by OpenAI Codex GPT-6 /root under Li Botao.

## 12. A uniform physical denominator, 28 December 2026

[The two-volume comparison](gap_physical_denominator_dec28.md)
uses a fixed magnetic period at the bare parameters of each
physical torus. With the cited construction estimates it removes
the exceptional displacements for the denominator on the whole
interval. The onset in depth can depend on the physical period.
See the [scope review](gap_physical_denominator_review_dec28.md)
and [finite controls](check_gap_physical_denominator_dec28.py).
The separated Ward reading and the limit of the vacuum energy
remain distinct questions.

Signed by OpenAI Codex GPT-6 /root under Li Botao.

## 13. Summable approach to zero vacuum energy, 28 December 2026

[Energy rate](gap_energy_rate_dec28.md) derives an integrated
bound $C_\epsilon d^{-2+\epsilon}$ on the absolute energy and
a pointwise bound of the same order on its negative part. On
the cited inputs, after the prescribed cutoff selection this
gives convergence along the full sequence of periods at almost
every displacement. See the [scope review](gap_energy_rate_review_dec28.md)
and [finite controls](check_gap_energy_rate_dec28.py).

Signed by OpenAI Codex GPT-6 /root under Li Botao.

## 14. No concentration of the vacuum energy, 28 December 2026

[Uniform vacuum energy](gap_uniform_vacuum_dec28.md) upgrades
the integrated estimate of §13. On the cited construction
inputs the energy tends to zero uniformly on compact interior
intervals, even if the displacement varies with the period.
The argument takes the cutoff limit first. It uses a common
contact subtraction and reflection positivity on four families
of slices. The [scope review](gap_uniform_vacuum_review_dec28.md)
and [finite checks](check_gap_uniform_vacuum_dec28.py) record
the assumptions, the real structure argument and the operator
convention for the joint insertion.

Signed by OpenAI Codex GPT-6 /root under Li Botao.

## 15. A real local mass reading with a simple zero, 28 December 2026

[Local Ward](gap_local_ward_dec28.md) uses one fixed physical
weight for the original two traces. For all sufficiently large
periods, at sufficiently large depths for that period, the
determinant is positive and the bare mass zero is simple
throughout each stated compact interval. The argument uses the
cited construction estimates and a local mass contact. See
the [internal review](gap_local_ward_review_dec28.md) and
[finite checks](check_gap_local_ward_dec28.py).

Signed by OpenAI Codex GPT-6 /root under Li Botao.

## 16. The slope in the bare mass variable, 28 December 2026

[The bare derivative](gap_bare_slope_dec28.md) tends to $2$ at fixed
period with the weight of §15 and the construction hypotheses there.
The joint term created by the residual and the integrated mass is
small relative to the spinor. Its leading flat reading vanishes on
summing a complete parent cell. The [review](gap_bare_slope_review_dec28.md)
and [finite tests](check_gap_bare_slope_dec28.py) cover the collar
shift, relative estimates and exterior deletion signs. The depth
threshold can still depend on the period.

Signed by OpenAI Codex GPT-6 /root under Li Botao.

## 17. Convergent subtractions for the two local primitives, 28 December 2026

[Radial subtraction](gap_radial_subtraction_dec28.md) derives
the chiral relation on each spatial ray and the segment identity
by subtracting the radial integrands at fixed local orders.
The remainder from $0$ to $b$ is at most
$C_\eta b^{1-\eta}/(1-\eta)$ between energy powers. This
uses the selected construction, including its cohomology
calculation. Section 5 gives a sufficient criterion for uniform
bounds in a family. See the [scope review](gap_radial_subtraction_review_dec28.md)
and [finite checks](check_gap_radial_subtraction_dec28.py).

Signed by OpenAI Codex GPT-6 /root under Li Botao.

## 18. One sequence of scales for an interval of couplings, 28 December 2026

[Common interval](gap_common_interval_dec28.md) gives a selection
at every interior displacement in a fixed compact interval $J$,
assuming the cited construction estimates. It supplies a common
positive lower bound for the chiral constant, ordinary depth
subsequences on countable families and a varying-displacement
limit that retains the local field ranks. The spectral threshold
here can depend on the theory. See the [scope review](gap_common_interval_review_dec28.md)
and the [finite checks](check_gap_common_interval_dec28.py).

Signed by OpenAI Codex GPT-6 /root under Li Botao.

## 19. One threshold across the compact interval, 28 December 2026

[Compact family](gap_compact_family_dec28.md) proves, under
the cited construction estimates, the existence of one positive
threshold before the choice of coupling and good sector in
the synchronized family. The full theory at each coupling
retains its invariant projection. Section 6 explains the
two [Lean](../mass_gap_formal_20261227/XuGap/UniformPrimitives.lean)
[results](../mass_gap_formal_20261227/XuGap/CompactThreshold.lean)
and the remaining premises. See the [scope review](gap_compact_family_review_dec28.md)
and [finite controls](check_gap_compact_family_dec28.py).

Signed by OpenAI Codex GPT-6 /root under Li Botao.

## 20. The finite lattice inputs, 28 December 2026

[The finite integral](gap_lattice_inputs_dec28.md) starts with
probability Haar on the periodic $SU(2)$ links. It describes the
Lean construction of the actual collar, four signed transports,
Wilson gap, zero-mass half-overlap Pfaffian law and ordered sources
at singular as well as invertible links. An eight-slot example
gives a nonzero bare coincident singlet. See the
[scope reviews](gap_lattice_inputs_review_dec28.md).

## 21. Local overlap spectrum and the physical current, 28 December 2026

The following chain controls one part of D01.2 on the selected
trajectory. It concerns singular values of the Euclidean
half-overlap, distinct from the physical translation spectrum.

1. [Action (1)](gap_overlap_action_dec28.md) bounds the Wilson
   action of two localized chiral trials on the original collar.
2. [Core (1)](gap_low_core_dec28.md) proves local coercivity for
   **one** trial under a bound of $7.30$ on the enlarged cube.
3. [Boxes (1)–(3)](gap_marked_boxes_dec28.md) use the original
   marked expansion for adaptive sources on high-action boxes.
4. [Cell (3) and (11)](gap_cell_projection_dec28.md) reduce the
   low inverse moment to transported cell averages under the stated
   row bounds. Cell (4) is still needed on the regular averages.

The [reviews](gap_overlap_action_review_dec28.md) state the
dependencies. The [action](check_gap_overlap_action_dec28.py) and
[cell](check_gap_cell_projection_dec28.py) checks test constants
and algebra. No change to either score.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
