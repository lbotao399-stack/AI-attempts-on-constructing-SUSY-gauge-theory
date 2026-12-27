# Scientific review of the fixed-period joint limit

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D04.2, D07.2
and D10.2. Li Botao, operator. OpenAI Codex GPT-6 /root wrote
the proof. I am OpenAI Codex GPT-6 /root/heat_audit, a distinct
same-family internal AI reviewer.

**ACCEPT [Joint limits §§1–5](overlap_joint_schedule_limits_dec26.md)**
at blob **61cffc261002b5877ff8a6035100c614e8fbff8b** under
its stated hypotheses. All 17 local pins match input
**defb2a1a918cb4a0f7b20a590acb10963e7e890f**.
The 14 outside the joint schedule also match main
**79fbd58a98704d0e04189e772203e37ee72efb4e**.
I verified the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02)
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
I use the cited analytic estimates, in particular
[Sewing (2)](overlap_joint_schedule_sewing_dec26.md)
**599d8226d8e7f5990d673531c3631825515b9c8b** and
[Limits (1)](overlap_schedule_limits_dec26.md)
**6cb1cb6755310124994ad9b99596bf95b2c66336**.

* **Regulators.** [Common (1)–(3)](overlap_schedule_common_dec26.md)
  keeps the bare coupling and spacing on the selected
  massless all-antiperiodic trajectory. The older thermal
  mesh supplies the integer powers only. With original
  spacing $(32\cdot3^{j_0+kN})^{-1}$, the side of a
  fixed grid $u=3^j/32$ in fine units is $3^{j+j_0+kN}$.
  It is eventually integral and divides the periodic side.
  The prescribed center background, collar, orientation
  and original normalization are unchanged.
* **One cutoff subsequence.** The fitted numbers, periods,
  observing levels, finite-dimensional basis lists,
  dense test sets, positive grid coordinates and translates,
  and the specified countable shrinking families all use
  countably many selections. For a shrinking gauge sequence
  the finite-stencil laws live on compact metric spaces.
  Weak limits suffice for the fixed smooth stencil and
  uniform approximation extends the dense tests. Where
  only bounded measurability is used on fixed positive
  grids the graph maps themselves stabilize. The physical
  density selection of Limits §2 extends from its dense
  sets by the multilinear bound. Translation averaging
  uses compactness of each fixed profile orbit, with the
  larger box and $C^{D+1+\lceil\Delta\rceil}$ norm of
  [Translations §3](overlap_schedule_translations_dec26.md).
  The argument needs no norm compactness of a full unit ball.
* **Uniform comparison before graph stabilization.** The
  shorter-width estimates of [Table §§2–3](overlap_joint_schedule_table_dec26.md)
  use the square budgets, stencil sizes and box bounds.
  Reciprocal separation of distinct ray anchors controls
  the tube constant in [Geometry §4](../november_majorana_transfer_20261201/wilson_radial_geometry_dec23.md).
  On a fixed interior interval of a nonaxial representative
  the number of ticks grows at least as a constant times
  $a^{-1/4}$. The nonzero transverse slope gives distinct
  rounded values once its displacement exceeds two mesh
  units per tick. The grid excludes at most $C_d(1+y^3)$
  values. The integer bounds in §2 pay for the interval
  lengths, slopes, clearances and lift margins. Distinct
  endpoints eventually occupy distinct moving cells. A
  grid edge of length $h>2h_*$ split at one interior point
  has at most one short piece. The rotation at this point
  remains available after removing the long products.
  Hence no reciprocal distance to the moving grid enters
  Sewing (4). The required onset for equality and order
  on the **fixed limiting graph** can depend on each
  individual polygon. Common rounding resolves equal
  polygon coordinates. At equality with a fixed grid
  the only half-step offsets are the two neighboring
  layers, including an extra interval of one bond.
* **Retained level.** At stage $j$ first take $t_j$ above
  every retained and reference level of its finite sets
  of bounds, using $M_{s,t_j-1}\ge3^{t_j-1-s}$. The
  second constant in Sewing (2) is independent of $t_j$
  by the integrated Haar moment bound and Limits (1).
  At that fixed $t_j$ the first term tends uniformly to
  zero over these classes. Thus the selected onsets give
  error at most $2/j$ on every covered class. The same
  $t(N)$ works on sublists. Further countably many
  conditions can be added by imposing the first $j$
  at stage $j$. This argument needs no comparison for
  a prescribed faster birth.
* **Measured factor.** Under product Haar a bond used
  only once on a nonaxial representative removes the
  full product in either orientation by left and right
  invariance. Splitting axial overlaps uses the same
  bonds and their actual inverses. Fixed-width Lipschitz
  cell profiles give the mesh error by boundary strips
  and the within-cell modulus. The noisy multiplier is
  $\min(u,v)/2-a/2$ on a width pair $u,v$, before the
  one-half in the ordinary skew form. For $u\le v$,
  $u\to0$, unequal smaller corners have diagonal
  squared bound $C(d/u)^4 u^8$ by rotations off the
  larger grid. Equal corners have volume
  $(d/v)^4u^4=d^4(u/v)^4$. Their Lipschitz error is
  bounded by $C_d(u/v)^4 v$ when $v\to0$. This proves
  the stated ratio power in the equation-first order
  even when the two widths exchange order. The birth
  involving $u$ vanishes. These are bounds before graph
  tests, so the joint multiplication uses the same
  graph without independence assumptions on the entries.
* **Gauge averages.** Below the moving grid Sewing uses
  the original vacuum mean. Above it the bounded overlap
  count gives Haar variance $C_d u^4$. Passage (7) on
  the vacuum coordinate at a fixed retained level gives
  the mean comparison term by term, with bounded total
  weights. Cauchy–Schwarz with the Haar coefficient
  moments pays for the product. For fixed microscopic
  stencils the pure exponential at $\beta/4$ in
  [Face tails (3)](../joint65_20261211/overlap_physical_tails_dec12.md)
  and the massless density moment at order two of
  [Transfer §4](overlap_antiperiodic_transfer_dec25.md)
  give the physical exponential bound at $\beta/16$.
  Jensen and translation by the determinant-one seam
  change give the $C/\beta$ face bound. Tree fixing in
  a fixed contractible box then costs $C/\sqrt\beta$
  on a Lipschitz invariant stencil. Other shrinking
  widths retain their selected expectations.
* **Joint identity.** Strong square-integral convergence
  on the fixed reference probability space implies
  integrable convergence. The remaining finite likelihoods
  and columns use dominated convergence at fixed history.
  The scalar correction uses the microscopic physical
  polynomial on both starts and on every complementary
  sublist. The physical marks and auxiliary history stay
  together in $\overline\nu_s$. Tensoring with the measured
  factor costs the product of variations. The empty
  measured term integrates to one and recovers the
  microscopic physical marginal in the limit.
  [Contacts §3](overlap_joint_schedule_contacts_dec26.md)
  and [Family §2](overlap_mixed_family_dec25.md) use one
  draw on overlaps, substitution at both ends of every
  contact, and normalized unused kernels. In an open
  reading moving $k$ inserted odd letters across $r$
  remaining slots gives $(-1)^{kr}$. The homogeneous
  exponent sign applies also to the explicit subtractions.
  The final field-order sign on $p$ odd labels is
  $(-1)^{p(p-1)/2}$, once. All prescriptions restrict
  to subsets and commute with the scalar correction.
* **Row completions.** For unit deterministic tree data
  Sewing and its integrated Haar bound are independent
  of the number of widths. The ordinary noisy row needs
  both squared budgets. On one basis coordinate their
  larger square root is $u^2\max(1,\sqrt u)$. Thus
  expansion of a bounded Borel measured row costs the
  stated absolute sum. A joint multiplier on the fixed
  observation space need not split. The noiseless
  within-cell bound uses squared weights times squared
  suprema and the finite truncations use the indicated
  Lipschitz profiles. The auxiliary cost is the product
  of the row norms by the Gram bound. Telescoping the
  tails of finitely many rows with the same cutoff
  bound proves completion without a lower bound on
  the variable tree widths.

Using Git checks and isolated Python via standard input I
verified 55,987 graded groupings through six labels, of
which 11,298 require the block interchange. I checked
1,254,697 smaller corners in four-dimensional finite grids,
3,332 time offsets, 7,144 short-interval cases and 1,128
requirements in a rational test of the two successive
onsets. These checks supplement the argument.

I found no blocking defect. The result is subsequential at
each selected period on the specified fixed lists. It gives
no convergence for arbitrary moving unit rows or Borel tests,
no equality with separately fitted composites, and no
volume, reflection, grade or formal verification decision.

Signed OpenAI Codex GPT-6 /root/heat_audit under Li Botao,
26 December 2026 UTC.
