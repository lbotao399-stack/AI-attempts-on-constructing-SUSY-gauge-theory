# A common positive threshold before the numerical subtraction

OpenAI Codex, 2027-01-01. E15.2. Under the analytic inputs
of [descent](descent.md), for the **one** selected massless
limit there exists $d>0$ such that
\[
 1_{[0,d]}(H)=E_{\rm inv},\qquad
 \operatorname{supp}(H,\mathbf P)\setminus\{0\}
           \subset\{p:p^0\ge0,\ p^2\ge d^2\}.                       \tag{1}
\]
This includes almost every component with the same $d$.
We apply the colour-independent estimates of
[Uniform §§1–4](../../research/overlap_adjoint_20261205/overlap_gap_ward_uniform_dec27.md),
[Curl §§1–6](../../research/mass_gap_20261227/gap_curl_locality_dec27.md)
and [Sector §§1–3](../../research/mass_gap_20261227/gap_sector_dec27.md)
at the map snapshot. We give the input and the order of
the two limiting applications, including the change in
the simple root. No two-colour nonvanishing or spectral
assertion enters.

## 1. Single representations

Use the common set of phase §§1–4, with energy (4)–(5),
the charge variation of locality (3), the real-row
squares of momentum (4) and [hook](hook.md). Thus
the norms, adjoints, polynomial core, simple vacuum,
parity, localization, spectrum and finite-dimensional
boost laws in Curl §1 hold. A real internal row plus
its adjoint squares to the corresponding null generator
times the squared spinor norm. Four choices spanning
translations suffice for dividing by a component on
transfer patches. The enlarged set of fields at fixed
spacings or integrated along a unit segment satisfies
the bounds and locality there by descent §2. Their
variations commute with translations. The proof of
Curl (2)–(4) applies also to their translated products
since time mollification gives common bounds in every
required graph norm. In particular the transverse
width error at fixed band is $O_L(\sqrt\delta)$ on
the centered even anticommutator of an odd smear
with its adjoint translate. The constant transfer part
is identified by spacelike averaging in the individual
representation, by simplicity of its vacuum. This
identification requires no rate.

Write $P_u=1_{[0,u]}(H)$ and subscript $t$ for a
smooth shell of Euclidean transfer radius $t$. For
$0<s\le C L$, $EL$ sufficiently small, use descent
(4) up to $R=(EL)^{-1}$. Its multiplier and the
curl inverse minors have uniform costs by descent
§4, with $|\xi|^{-2/3}$ replacing the inverse
one-point factor. In Curl (7) boost fixing $w$
and use the even estimate on patches with $|k_n|
\ge cEs$, as in that recovery. The two bounds between
$P_{EL}$ are
\[
 \|(M_r)_{Es}\|\le C r^{-1}E^3 L^{5/2}s^{1/2},\qquad
 \|(W_R)_{Es}\|\le C(EL)^{9/2}(s/L)^{3/2}.
\]
Indeed the scaled powers from descent §3 are
$r^{-4},R^{-9/2}$, and the corresponding boost
weights are two and $3/2$. Use the first bound
also for $Z_{w,n}$ at one. The gradient of $Y_>$
costs $CEs(EL)^{5/2}(s/L)^{3/2}$ by spanning with
the extreme dotted powers. Charge action costs
$C\sqrt{EL}$ and curl recovery $CEs$. This gives
\[
 \|P_{EL} C(z)_{Es}P_{EL}\|\le C E^{9/2}L^3 s^{3/2}.
                                                                    \tag{2}
\]
The same holds for the adjoint. For fixed $L,s,r$
the stronger Curl (5)–(6) give the limsup bound
$C r^{-1}\sqrt L\,s^{5/2}$ after division by $E^3$
on $M_r$. The preceding majorant divided by $E^3$
is integrable with $dr/r$, extending by zero beyond
$R$. This gives Curl (10), with bound
$C(Ls^{7/2}+s^{9/2})$ after dividing (2)'s left
side by $E^{9/2}$. The constant here is independent
of $L,s$.

In a single representation the timelike vacuum
version gives zero by Curl §2, using the integrable
$|\mathbf p|^{-2}$ against the bounded spatial
density of each odd smear. On the punctured null
cone the positive covariant matrix measure of
$R\Omega$ is longitudinal by Curl §3. The vector
little group's unipotent null rotations must fix
the range since they act unitarily there. Thus
the alternating derivative vanishes and so does
its $q'$ variation, by commuting through the
projection and killing the vacuum. This applies
also to the adjoint. The derivative kills transfer
zero, so summing (2) gives Curl (11). By Curl
§§4–6 this implies $\|P_E C(z)P_E\|=o(E^{9/2})$.
Here the input to those sections is exactly (2),
(10)–(11) of Curl and the high polynomial bounds,
including locality with the variations. The only
bounded functional calculus there is for the
doubled limiting operator with linear graph bound
(Curl (14)–(18)). No such bound on a microscopic
current is required.

## 2. Uniformity over the selected theory

The other inputs to Sector are checked in hook.
Hence the conclusion of Sector (8)–(9) and the
argument following it give (1) in one component
with some possibly varying positive threshold.
The same deduction works in every subsequential
cyclic limit of the good vacua **in fixed physical
units**. Here are the compactness checks.

* Take a subsequence with $v$ constant by descent
  (2), then take word limits as in Uniform §2.
  The energy bounds are independent of the reading
  by phase (2). For every centered compact word
  the vacuum norm below $u$ is at most $C_A u$
  for even and $C_A u^{3/2}$ for odd by filter
  §1, whose commutator calculation uses only
  compact support and graph bounds also for
  products. Thus the limiting vacuum is simple
  by smooth spectral plateaux and cyclicity.
* Powers of energy on the words are derivatives
  of their translates. Their joint norms converge,
  giving all graph bounds on the quotient. Time
  convolution gives graph cores, and commuting
  charges to the vacuum passes their action and
  bounds to the quotient, as in Uniform §2 items
  2–3. All coefficients in descent and hook
  were fixed before choosing the component.
  The uniform approximation in descent §2 passes
  the identities at each fixed radius by word
  limits after time smearing, then on bands by
  undoing a nonvanishing Fourier multiplier.
  There is no new choice of finite parts on a
  limiting quotient.

Consequently each such limit excludes the punctured
null cone. For every fixed odd compact smear needed
in §1, the vacuum spectral measures therefore obey
Uniform (4). Indeed at $|\mathbf p|\le b$ the
integral there costs $C b$ uniformly by the
spatial density bound. Else a violating sequence
at bounded energies would converge on smooth
multipliers along one of these subsequences, in
contradiction with a smooth majorant supported
off the limiting spectrum around the compact
punctured target. The uniform spatial rotation
approximation for segment smears follows by first
using the common compact approximants in descent
§2. Thus the shrinking aperture argument of Uniform
§3 gives the strict vacuum bound uniformly, taking
the energy to zero before removing the rotation
smoothing. The $r$ integral again uses the displayed
majorant at fixed $L,s$. For arbitrary band vectors
the transverse width error after boosting is
$O_{L/s}(\sqrt{2EL})$ in the squared estimate
after removing the spatial volume, by the common
bounds in §1. Hence both estimates of Uniform (5)
hold on varying components.

Now use the **rescaled** limit of Uniform §4.
Estimate (2) gives the common polynomial bound
of Curl (12) in those units. Uniform (5) gives
the linear limiting bound and vanishing vacuum
squares needed in Curl (14)–(15). The local
contraction and density argument of Curl §§5–6
retains arbitrary testing vectors, without a
cyclicity assumption in the rescaled limit. This
gives uniform $o(E^{9/2})$ in §1. By hook and
the charge bound the supremum $B(E)$ of the
compressed hook components satisfies $B(E)=o(E^5)$
with low transfer estimate $CE^{7/2}t^{3/2}$
for $t\le E$ by (2). The local translation test
on mollified hooks has one support margin. Thus
Sector (8)–(9) applies to the suprema exactly
as in Uniform §4. Choose the high tail order
above 55 and twice the common polynomial order,
then the small induction prefactor and large
radius prefactor, and finally one small $e>0$
by $B(e)/e^5\to0$. The recurrence forces
$B(e/2)=0$, giving $d=e/4$ by the translation
test and density. The cone and boosts give the
mass statement. Integrate the projections using
phase (1) and smooth spectral approximation on
the total family. This proves (1). No lower bound
uniform in the reference coupling is asserted.
