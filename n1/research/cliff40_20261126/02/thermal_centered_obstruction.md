# Cliff40-02: the centered Majorana body fails the literal October input symmetry

Issue [#136](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/136), umbrella #134; Wilson–Majorana, bounded C15 input-supplier result.

Human operator: **Li Botao**. Author: **ChatGPT, GPT-6 Astra Pro,
`task_map_audit` agent**. Main input:
`8a3955f7e378c1e7779e4e9123f4a83a8ce63e84`.
This is a mathematical argument with exact finite checks, not a Lean proof.
The independent review is a separately attributed file in this packet.

## 1. Result and exact scope

For the **actual raw shortest-path block of N15**, the positive bare
Majorana multiplier

\[
b^{-6V_c}\frac{\operatorname{Pf}\!\left[C_f
  \left(D_W(m;U)+bQ(U)^TQ(U)\right)\right]}{\operatorname{Pf}(C_f)}
\tag{1}
\]

is not invariant under all one-site **fine** translations on any open
mass interval. This holds on arbitrarily small compact-link neighborhoods
of the identity, on every cubic lattice with ratio three and coarse side
at least four. Every spinor and color coordinate is retained.

Consequently, the literal October `Rep.Lawful` cannot represent the bare
Wilson body multiplied by (1), uniformly on such a mass interval.
`Rep.Lawful.labels.moves` implies exactly the translation invariance that
fails. This obstruction precedes questions about decay constants,
large-field estimates, or the one-loop coefficient.

The statement concerns an **open-domain input class**, not a proof of
noninvariance at an arbitrarily specified tuned mass. It does not rule out
an exact modified producer, a family carrying block origins, or the
coarse body produced after the complete joint integration. It does not
apply the trace calculation to the different polar-corrected block.

The proof also gives the exact surviving covariance, including thermal
seams, the full source algebra and its axial variation. A two-coefficient
replacement for the scalar curvature identity is proved conditionally on
the corresponding actual `Moves`; those hypotheses must still be supplied.

### Inputs

1. [N15, definitions 1.1–1.5 and Q1–Q5](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/cfdabc5d342474f46eaf425c24367afaa7c2d2e3/n1/research/october_recovery_20261125/15_majorana_block.md),
   blob `e1a695158d0d8dc34b9537e7fa439afc77c68f79`.
2. [Reviewed bare gap and calendar note](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/72cd7b4a952082f23555239bfa7ea9eef3b4bca4/n1/research/october_route_20261125/w2_fermion_block/uniform_block/gap_decay_and_calendar.md).
3. [Earlier symmetry audit](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/0d6283ea26755b4393ee75194c68b03fc33a6427/n1/research/october_rg_inheritance_audit_20261125/symmetry/symmetry_audit.md).
   Its 68/6/4 local tensor count is prior work. The new result here is the
   explicit raw-block translation obstruction and its literal input-contract implication.
4. October source, detached locally and checked at
   `3456e5e75cf8d4cd558955a5c7638fba2d68f464`:
   [archive](https://github.com/yang-mills-group/OpenAI-YM-20261028/tree/3456e5e75cf8d4cd558955a5c7638fba2d68f464).
   Exact declaration locations and file hashes are in `source_registry.json`.

## 2. Fixed conventions and the two gauge configurations

Retain N15's notation: \(L=3\), \(N=3n\), \(n\ge4\),
\(\Lambda=(\mathbb Z/N)^4\), \(V=N^4\),
\(\Lambda_c=(\mathbb Z/n)^4\), \(V_c=n^4\),
\(B(X)=3X+\{-1,0,1\}^4\). Direction zero is antiperiodic time.
The charge matrix, Wilson operator and raw block are exactly N15's:

\[
(Q\psi)(X)=\frac19\sum_{r\in\{-1,0,1\}^4}
 \Pi(X\leftarrow3X+r)\psi(3X+r),
\qquad
\Pi(X\leftarrow x)=\frac1{M(r)}\sum_{\wp\in\mathcal P(r)}W(3X+\wp).
\tag{2}
\]

All paths in (2) stay inside their own centered cell. The temporal seam
contributes the same endpoint sign to all paths from a fixed center to
a fixed endpoint: inside this lifted cell the seam connection is flat.
This sign cancels in every expression \(\Pi\Pi^T\) below.

Use a spatial bond in direction 1. The configuration denoted
\(U_{\mathrm{out}}\) has all links equal to the identity except the bond
\(e_1\to2e_1\); the configuration \(U_{\mathrm{in}}\) is its translation
by \(-e_1\), with the exceptional bond \(0\to e_1\).
The exceptional fundamental link, for real \(t\ne0\), is

\[
 U(t)=\frac{(1-t^2)\mathbf1+2it\sigma_3}{1+t^2}\in SU(2),
\qquad
 \cos\theta=1-\frac{8t^2}{(1+t^2)^2},
\tag{3}
\]

where \(\theta\) is the rotation angle of its adjoint transport.
Only the character \(\operatorname{tr}_{\mathbf3}\operatorname{Ad}U(t)
=1+2\cos\theta\) will be used. In particular,

\[
 \|U(t)-\mathbf1\|_{\mathrm{op}}
 =\frac{2|t|}{\sqrt{1+t^2}}.
\tag{4}
\]

Every nontrivial plaquette of either configuration is \(U(t)\) or
\(U(t)^{-1}\). Thus (4) puts both fields in every prescribed positive
small-link and small-curvature neighborhood by choosing \(t\ne0\)
sufficiently small. This is not a large-curvature-only example.

The bond \(e_1\to2e_1\) joins different cells. No path in (2) uses it, so
the exterior configuration has the same \(Q\) as the identity gauge field.
The interior bond appears only in the cell with center zero.

## 3. Exact full-spin, full-color trace deficit

An endpoint \(r\) uses the interior bond only if \(r_1=1\). Write
\(k=|r|_1\) just for its path length. A shortest path uses the bond
\(0\to e_1\) precisely when its first step is \(+e_1\). Of its \(k!\)
equally weighted step orders, exactly \((k-1)!\) have this property.
Therefore

\[
\Pi(0\leftarrow r)
=s(r)\left[\left(1-\frac1k\right)\mathbf1
                  +\frac1k\operatorname{Ad}U(t)\right]
\quad(r_1=1),
\tag{5}
\]

where \(s(r)\in\{-1,1\}\) is the seam endpoint sign. For all other
endpoints, \(\Pi=s(r)\mathbf1\).

For any orthogonal adjoint rotation and any real \(p\), exact multiplication gives

\[
\begin{aligned}
\operatorname{tr}_{\mathbf3}
 [((1-p)\mathbf1+p\operatorname{Ad}U)
  ((1-p)\mathbf1+p\operatorname{Ad}U)^T]
&=3-4p(1-p)(1-\cos\theta).
\end{aligned}
\tag{6}
\]

The endpoint multiplicities with \(r_1=1\) are

| \(k\) | endpoints | \(p\) | sum of \(p(1-p)\) |
|---:|---:|---:|---:|
| 1 | 1 | 1 | 0 |
| 2 | 6 | \(1/2\) | \(3/2\) |
| 3 | 12 | \(1/3\) | \(8/3\) |
| 4 | 8 | \(1/4\) | \(3/2\) |
| total | 27 | | \(17/3\) |

The coefficient \(1/9\) in \(Q\) is squared, and all four spinor
coordinates multiply the color trace by four. Hence, on every admitted
volume,

\[
\boxed{
\operatorname{Tr}\big(Q(U_{\mathrm{out}})^TQ(U_{\mathrm{out}})
                     -Q(U_{\mathrm{in}})^TQ(U_{\mathrm{in}})\big)
=\frac{272}{243}(1-\cos\theta)
=\frac{2176t^2}{243(1+t^2)^2}.}
\tag{7}
\]

For \(t=1\), the trace deficit is exactly \(544/243\).
For \(t=1/10\), it is \(217600/2478843\).
All other cells cancel in the difference. No eigenspace, color direction,
spinor coordinate, source monomial, or winding sector has been removed.

## 4. From the trace to the actual Pfaffian obstruction

The full Wilson–Majorana matrix has size \(12V\). The normalized
Pfaffian in the next display is a monic polynomial in \(m\) of degree
\(6V\), because \(D_W(m)=m\mathbf1+D_W(0)\). Its next coefficient is

\[
\left[m^{6V-1}\right]
\frac{\operatorname{Pf}[C_f(m\mathbf1+D_W(0)+bQ^TQ)]}
     {\operatorname{Pf}(C_f)}
=\frac12\operatorname{Tr}(D_W(0)+bQ^TQ).
\tag{8}
\]

Here \([m^j]\) means the coefficient of that power in the finite polynomial.
To prove (8), square the normalized Pfaffian. The result is
\(\det(m\mathbf1+D_W(0)+bQ^TQ)\). The coefficient of
\(m^{12V-1}\) in the determinant is the trace; the coefficient in the
square of the monic Pfaffian is twice the coefficient in (8).
This is a polynomial identity and makes no expansion assumption on \(m\).

Since \(N\ge12\), nearest-neighbor hops do not meet their own starting
site. Thus \(\operatorname{Tr}D_W(0)=48V\) independently of the gauge field.
Combining (7)–(8) gives

\[
\boxed{
\begin{aligned}
\left[m^{6V-1}\right]
\frac{\operatorname{Pf}[C_f(D_W(m;U_{\mathrm{in}})+bQ_{\mathrm{in}}^TQ_{\mathrm{in}})]
     -\operatorname{Pf}[C_f(D_W(m;U_{\mathrm{out}})+bQ_{\mathrm{out}}^TQ_{\mathrm{out}})]}
     {\operatorname{Pf}(C_f)}
&=-\frac{136b}{243}(1-\cos\theta)\\
&=-\frac{1088bt^2}{243(1+t^2)^2}\ne0.
\end{aligned}}
\tag{9}
\]

The two Pfaffian polynomials consequently differ. Their difference has
degree \(6V-1\), so it cannot vanish on any nonempty open mass interval.
This statement includes every open interval in the reviewed bare gap domain

\[
m> -\min\left(b,\frac1{54}\right),
\qquad
\operatorname{Re}(D_W(m)+bQ^TQ)
\ge\left(m+\min\left(b,\frac1{54}\right)\right)\mathbf1.
\tag{10}
\]

The normalized Pfaffian is strictly positive there, by the real
nonvanishing interpolation of N15 Q5(e). Hence the obstruction does not
rely on a Pfaffian zero or sign change.

There is also an explicit finite set of small positive mass candidates:
for \(b=1\), among

\[
m=\frac{j}{648V},\qquad 1\le j\le6V,
\tag{11}
\]

at least one has unequal multipliers, since a polynomial of degree
\(6V-1\) has at most \(6V-1\) distinct roots. Every mass in (11) belongs
to \(0<m\le1/108\). The certificate checks (7), not a large finite
Pfaffian or which candidate realizes the inequality. The proof of (11)
is the exact degree argument.

The factor \(b^{-6V_c}\) in (1) is independent of the field. Switching
between N15's normalized Berezin convention and the physical retained-field
normalization changes only the specified nonzero, field-independent
factor at this step. It cannot remove (9). In particular, N15 Q5 Remark (ii) fixes \(b=1\), \(L=3\), and
\(\chi=\sqrt3\,\chi'\). The kernel becomes

\[
K\,d_C\chi
=3^{-6V_c}\exp\!\left[-\frac32
 \left(\chi'-\frac{Q\lambda}{\sqrt3}\right)^TC_c
 \left(\chi'-\frac{Q\lambda}{\sqrt3}\right)\right]d_C\chi'.
\]

Thus the physical block \(Q/\sqrt3\) with coefficient three has exactly
\(D_W+Q^TQ\) as its stabilized fine matrix, and its retained normalization
is \(3^{-6V_c}\). This is still field independent, so (9) at \(b=1\)
applies unchanged. The same is true of an extensive scalar vacuum
subtraction.

## 5. Why the literal October input contract fails

At the exact October source, `YM/RG/Activities.lean` defines
`Activities.Valid.moves` as `forall s b, Nonempty (A.Moves s b)`.
`Moves` transports every regular label, forced label, support, inventory,
eligibility test and value. It is not invariance of a sum after forgotten
addresses.

The proved declaration
[`YM.Push.Local.eval_pull`](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Push/LOCAL_SPLITTING/Transport.lean)
states for every actual `R.activities.Moves s b`:

\[
R.\mathrm{eval}(\mathrm{pull}\ s\ b\ U)=R.\mathrm{eval}(U).
\tag{12}
\]

Its proof keeps the complete forced gas and all indicator tests. The
`PathData.inChannels` part is invariant under all signed rotations and
all unit translations by `channels_pull`; reindexing the complete
`Moves` gives `exponent_pull` and then (12).

The first incoming Wilson body is
\(\rho(U)=\exp[-\beta E(U)]>0\), where \(E\) is the Wilson plaquette
energy in the repository normalization \(\beta=4/g_a^2\).
It is invariant under the translation taking \(U_{\mathrm{out}}\) to
\(U_{\mathrm{in}}\). Multiplication by (1) is not. Therefore there
is no lawful literal October `Rep` with evaluation equal to this product
for all fields and all masses in any open interval.

**Quantifiers:** for every \(n\ge4\), every \(b>0\), every positive
small-field radius and every nonempty open mass interval in (10), there
are two translation-related fields in that radius and a mass in the
interval for which (12) fails for the physical body multiplier.
This is the required input-class obstruction. It does not assert that
the exceptional polynomial cannot vanish at one selected mass.

`CONNECTED_ACTIVITY_JETS_E6.Intake.cap` requires this same `R.Lawful`.
Consequently, the literal `Intake` cannot be imported by relabeling the
new multiplier as a pre-existing admissible activity. Moving the factor
inside a modified exact integrand is a possible future construction,
but its admission and connected bounds need a new supplier theorem.

## 6. The exact symmetry that survives

### 6.1 Thermal spin structure and its seam cocycle

Work first on the universal cover. A spinor obeys
\(\psi(x+Nz)=(-1)^{z_0}\psi(x)\) for integer winding vector \(z\).
A signed coordinate permutation \(R\), written as in N15
\(Re_\mu=\varrho_\mu e_{\varpi(\mu)}\), preserves this character
if and only if \(\varpi(0)=0\). The group has

\[
3!\,2^4=96
\tag{13}
\]

elements on the cubic torus. The other signed permutations map to a
different spin structure. No periodic sign redefinition on sites repairs
that change: its product around a winding loop is one, whereas the
time/spatial exchange changes the winding character from \(-1\) to \(+1\).

For the affine map \(\phi(x)=Rx+a\) on integer lifts, use canonical
representatives \(0\le x_\mu<N\) and seam at \(N-1\). A representative
of the induced seam sign is

\[
z_\phi(x)=(-1)^{\lfloor(Rx+a)_0/N\rfloor},
\qquad
(\widehat\phi\psi)(x)=z_\phi(x)S_R\psi(\phi x\bmod N).
\tag{14}
\]

The spin matrix satisfies the N15 identities
\(S_R\varrho_\mu\gamma_{\varpi(\mu)}S_R^{-1}=\gamma_\mu\)
and \(S_R^TCS_R=C\). Explicit generators are

\[
S_{\text{reflection }\mu}=i\gamma_\mu\gamma_5,
\qquad
S_{\text{exchange }\mu\nu}
=\frac{i(\gamma_\mu-\gamma_\nu)\gamma_5}{\sqrt2}.
\tag{15}
\]

They are unitary and preserve \(C\); the lift is unique up to gluino
parity. Formula (14) gives, on each edge (with \(x+e_\mu\) reduced modulo \(N\)),

\[
(\phi^*s)_{x,\mu}=z_\phi(x)s_\mu(x)z_\phi(x+e_\mu).
\tag{16}
\]

For two integer affine lifts \(\phi_1,\phi_2\), the exact scalar cocycle is

\[
z_{\phi_1\circ\phi_2}(x)
=z_{\phi_2}(x)z_{\phi_1}(\phi_2 x\bmod N).
\tag{17}
\]

Indeed the omitted integer winding of \(\phi_2 x\) has the same temporal
parity after \(R\) precisely because \(\varpi(0)=0\).
Changing a lift by a whole temporal period changes (14) by the existing
central gluino parity. Equations (14)–(17) do not identify that parity
with the identity on odd sources.

### 6.2 Centered cells and full kernel/source covariance

At fixed block origin, the compatible translations are \(a=L a_c\).
For these transformations N15's exact relations hold:

\[
Q(\phi^*U)\widehat\phi=\widehat\phi_cQ(U),\qquad
D_W(\phi^*U)\widehat\phi=\widehat\phi D_W(U),\qquad
\widehat\phi^TC_f\widehat\phi=C_f.
\tag{18}
\]

The coarse spin action uses the **fine** seam sign at the block center,
as in N15; changing to another coarse seam is a separately specified
site-sign conjugacy. The exact Gaussian kernel is consequently covariant
as a polynomial in all fine and retained Grassmann generators.
Its determinant-one variable change preserves the Berezin measure.
For the original linear source, the transformed source is
\(\eta\mapsto\widehat\phi^{-T}\eta\), and similarly for the retained
source. Every higher source coefficient is transported by the tensor
power of this same map, with its original ordering. This covers repeated
source insertions and their contact terms because it is an identity of
the entire finite Grassmann algebra.

For translations not divisible by \(L\), one may retain a **family of
block origins**. This is a statement of covariance between distinct
auxiliary blocks, not a change to the physical regulator. Let the origin
be the fine site \(o\), so the centers are \(o+LX\). For the pullback
\(\phi(x)=Rx+a\), choose \(o'\) and \(a_c\) with

\[
Ro'+a=o+La_c.
\tag{19}
\]

Then \(\phi(o'+LX)=o+L(RX+a_c)\); the same path bijection proving
(18) proves the full covariance between the block at \(o'\) of
\(\phi^*U\) and the block at \(o\) of \(U\).
The body factors therefore transform **between origins**, rather than
remaining invariant at a fixed origin. Equation (7) proves the distinction
is nontrivial. Averaging over a global origin is not performed here; it
would create another kernel and require its own locality proof.

Because \(\int d_C\chi\,K=1\), integrating the entire retained
Grassmann algebra recovers every original source polynomial exactly,
regardless of origin. The failure of the scalar body alone to be invariant
does not break the microscopic translation Ward identity.

### 6.3 Axial/breaking source transport

The full spin action satisfies

\[
S_R^{-1}\gamma_5S_R=\det(R)\gamma_5.
\tag{20}
\]

Thus the pseudoscalar density and Wilson axial-breaking insertion have
the factor \(\det(R)\); an axial vector also has its vector factor.
Their sources transform contragrediently. For a site-dependent axial
parameter \(\alpha\), retain the exact variation

\[
\delta_\alpha\lambda=i\alpha\gamma_5\lambda,
\qquad
\delta_\alpha\left(\frac12\lambda^TC_fD_W\lambda\right)
=\frac i2\lambda^TC_f
 (D_W\alpha\gamma_5+\alpha\gamma_5D_W)\lambda.
\tag{21}
\]

There is no component truncation in (21). Keeping the retained variable
fixed, the exact block contribution is

\[
\delta_\alpha\log K
=ib(\chi-Q\lambda)^TC_cQ(\alpha\gamma_5\lambda).
\tag{22}
\]

For **every** polynomial \(F\) in the original and retained sources and
fields, the finite Berezin identity is

\[
\int d_C\lambda\ K\,e^{-\lambda^TC_fD_W\lambda/2}
\left[\delta_\alpha F
 -F\frac i2\lambda^TC_f(D_W\alpha\gamma_5+\alpha\gamma_5D_W)\lambda
 +ibF(\chi-Q\lambda)^TC_cQ(\alpha\gamma_5\lambda)\right]=0.
\tag{23}
\]

Its change-of-variables Jacobian is one since
\(\operatorname{Tr}(\alpha\gamma_5)=0\). Under (18)–(20), (23)
transforms to the same identity with
\(\alpha\mapsto\det(R)\,\phi^*\alpha\). Thus restriction to the
actual thermal/center-compatible transformations preserves the complete
axial/breaking identity, including the block insertion and source contacts.
It does not prove supersymmetry restoration or a critical mass trajectory.

## 7. Restricted curvature identity, with its unremoved anisotropy

The following is a proved **conditional replacement**, not a claim that
the bare fixed-origin multiplier supplies its hypotheses.

Keep October's `Projects A p c`, `total A o a b`, `quad`, and actual
address transformations, with `G.Simple` and `4 ≤ n.val` as in the
upstream statement. Suppose `A.Moves s b` is supplied for every
thermal signed permutation and every translation on the lattice on
which these activities are being represented. On an output coarse
lattice, center-compatible fine translations cover all such coarse
translations. On the original fine lattice, the fixed block does not.

Single-axis mirrors in `total_turn` force every off-diagonal pair of
distinct curvature planes to vanish: choose an axis belonging to one
plane and not the other, making the entry equal to its negative.
Spatial permutations identify all electric diagonals and separately
all magnetic diagonals; translations remove the anchor dependence.
Consequently the complete sum is exactly

\[
\begin{aligned}
\mathrm{quad}(\mathrm{total}\ A\ o)\,w\,z
={}&\mathrm{total}\ A\ 0\ (0,1)\ (0,1)
       \sum_{i=1}^3\langle w_{0i},z_{0i}\rangle\\
 &+\mathrm{total}\ A\ 0\ (1,2)\ (1,2)
       \sum_{1\le i<j\le3}\langle w_{ij},z_{ij}\rangle.
\end{aligned}
\tag{24}
\]

The proof of October `delta_bound` applies separately to either diagonal:

\[
p.\mathrm{threshold}^{2}
 |\mathrm{total}\ A\ 0\ (0,1)\ (0,1)|\le c,
\qquad
p.\mathrm{threshold}^{2}
 |\mathrm{total}\ A\ 0\ (1,2)\ (1,2)|\le c.
\tag{25}
\]

To see this directly, sum the corresponding `projection_diag` inequality
at the one anchor, use `p.loMass`, and use the actual `EBound` row. No
extra period or volume factor appears. Choosing the first coefficient as
the existing scalar shift leaves the exact residual

\[
\big[\mathrm{total}\ A\ 0\ (1,2)\ (1,2)
    -\mathrm{total}\ A\ 0\ (0,1)\ (0,1)\big]
\sum_{1\le i<j\le3}\|w_{ij}\|^2,
\tag{26}
\]

whose coefficient is bounded by \(2c/p.\mathrm{threshold}^2\).
It is not set to zero or declared irrelevant. `Rewrites.picked_sum`,
`first_split`, and the one-scalar `Return.yield_shape` must retain (26)
unless another theorem pays for it. No new anisotropic counterterm is
introduced in this packet.

For homogeneous bulk coefficients, the complete source-free local tensor
space through engineering dimension four is unchanged from the earlier audit:

\[
1+6+40+21=68,
\qquad
1+1+2+2=6\quad\hbox{under the thermal group}.
\tag{27}
\]

The six invariant directions are the vacuum, scalar Majorana mass,
temporal and spatial Majorana kinetic terms, and electric and magnetic
curvature squares. Independent reflections eliminate the Clifford
degree-three and degree-four mass slots, degree-two one-derivative slots,
off-diagonal one-gamma derivative slots, and off-diagonal curvature slots.
Spatial permutations identify only their respective spatial orbits.
These are restrictions on invariant **coefficients** when all translations
of the represented lattice are supplied; the complete field and source
algebra remains present. The raw fixed-origin fine body can also have
coefficients depending on the site's position inside its centered cell.
Those address-dependent slots are not identified with six constants and
are not discarded. This count does not cover a
non-gauge-invariant Chern–Simons density or replace the repository's
separate summed Ward proof excluding those channels.

## 8. Exact supplier map and anchor handling

The table is an audit of the actual declarations used by the selected
Rep/Intake/reset path, not a claim to replace every October module.
All entries refer to the pinned October archive above.

| Source and declaration | Exact affected hypothesis/use | Result here |
|---|---|---|
| `RG/Activities.lean`: `Moves`, `Valid` | All signed transformations and all translations of complete labels | Fixed raw \(Q\) admits the subgroup/family in §6; the all-fine-translation claim is false by (9) |
| `RG/PathActions.lean`: `inChannels` | Whole principal action averaged over every `Signed` | Its exact full invariance remains; it cannot absorb the noninvariant factor |
| `Push/LOCAL_SPLITTING/Transport.lean`: `channels_pull`, `exponent_pull`, `eval_pull` | Any supplied whole-label `Moves` implies equality of the entire evaluated density | Gives the no-admission implication (12) |
| same file: `reorient`, `format_reorient`, `density_reorient` | Matched source tensors, supports, masks, tests and label reindexing | Holds for any supplied actual subgroup move; the source action in §6 includes its spin and seam factors |
| same file: `parent_affine` | Odd ratio, fine translation is `r.embed b` | Exactly the center-compatible condition; does not state arbitrary unit reblocking |
| `Branch/Covariant.lean`: `channel`, `covary`, `Calendar.blocks_go` | The pure gauge kernel has full matched coarse/fine covariance | Pure statement remains true; joint fermion extension only has the subgroup at fixed spin structure |
| `RG/History.lean`: `Calendar.BlockControl`, `Rep.Lawful`, `History.Conv` | Full `Signed` gauge-kernel control; `Lawful.labels` is the literal incoming density contract | Gauge kernel control alone does not give the new density's missing `Moves` |
| `Push/SECTOR_MEASURE/Presented.lean`: `Fits`, `expel`, `use_gap` | Same path, clip, threshold, full represented density in exact identity | Algebra remains valid for its actual `Rep`; representation of the modified body has not been supplied |
| `AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Intake.lean`: `Intake.cap`, `allocation`, `Application.intake_at` | `R.Lawful` on the actual input, same paths and allocations | The literal supplier fails for the open-domain bare factor in §5 |
| `AnalyticBridge/VERIFIED_RESET_STEP/Spin.lean`: `spin_coord`, `LinearJet.turn`, `pull_field`, `hessian_turn` | Correct transformed anchor and nonwrapping coordinate lift; a reversed positive bond changes its base | The same formulas hold for thermal moves; no constant shift is discarded |
| `.../Projection.lean`: `quad_moves` | One specified move with matching support, anchor and function | Restricts without changing its proof |
| `.../Isotropy.lean`: `total_turn`, `isotropic`, `identity`, `delta_bound` | The first is per move; scalar isotropy uses mirrors and arbitrary plane permutations | Replace only the scalar consequence by (24)–(26) under actual subgroup moves |
| `.../Trays.lean`: `Collection.Local.transforms`, `Local.action`, `Local.fittings` | All `Signed` moves of original and generated labels | Per-move action survives; its full universal structure cannot be supplied from the restricted group |
| `.../Rewrites.lean`: `Local.picked_sum`, `Local.first_split` | Calls the one-scalar `identity` before regrouping indicators | Exact residual (26) remains |
| `.../Advance.lean`: `Return.yield_shape`, `Return.reset` | One-scalar residual and complete paid supplier data | No literal transfer of this scalar statement is asserted |

For clarity, October's affine direction is transformed with the exact
base-point correction

\[
\begin{aligned}
a.\mathrm{turn}(R).\mathrm{slope}_{\mu\nu}
 &=\varrho_\mu\varrho_\nu
   a.\mathrm{slope}_{\varpi(\mu)\varpi(\nu)},\\
a.\mathrm{turn}(R).\mathrm{at0}_{\mu}
 &=\varrho_\mu\left[
 a.\mathrm{at0}_{\varpi(\mu)}
 -\mathbf1_{\varrho_\mu=-1}
 a.\mathrm{slope}_{\varpi(\mu)\varpi(\mu)}\right].
\end{aligned}
\tag{28}
\]

This is the actual `LinearJet.turn` formula. The negative-bond base shift
accounts for the second term. Matched affine transformations preserve
distances, actual supports, nonwrapping and connected covers; they add no
price. A change to an unrelated anchor is not this operation. Its
polynomial-direction expense still belongs to the explicit E6 `Brush`,
`Suites` and `Weights.anchored_sale` suppliers. No unproved anchor-change
bound is hidden in the symmetry argument.

## 9. Verification, exclusions, and next step

Executed successfully:

```sh
python3 -I -B n1/research/cliff40_20261126/02/verify_centered_obstruction.py \
  --output n1/research/cliff40_20261126/02/centered_obstruction_certificate.json
```

The standard-library verifier enumerates all 633 shortest paths to all
81 endpoints, evaluates full spin/color Gram traces at five rational
link parameters, checks 155,520 exact seam-edge identities and 82,944
affine seam cocycles, checks all reflection/exchange generators of the
spin and axial action, and independently solves the mirror/orbit tensor
constraints. It uses no floating-point arithmetic. The analytic
all-volume conclusion follows from (7)–(12); the program does not compute
the full lattice determinant or certify a continuum theorem.

**Lean status:** no new declaration compiled; no placeholder counted as
proof. The listed upstream declarations were read at their exact source
revision. The source registry records their file hashes and line locations.

**Next mathematical interface:** either build a producer whose intake
retains the block-origin family and fixed thermal spin structure, or prove
a different exact source-preserving organization that meets the existing
literal input conditions. Merely improving the existing bare gap or
winding-tail bounds does not repair (9). The separate
`thermal_winding_bound.md` in this directory concerns spin-structure
dependence at a fixed block origin; it does not remove this obstruction.

No official criterion, counterterm, regulator, source normalization,
route status, or score is changed. Issue #136 has a rigorous bounded
obstruction and conditional symmetry replacement; the actual admitted
producer and full C15 closure remain open.
