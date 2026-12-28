# The rank-four magnetic pair and the four-space coefficient

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap. Li Botao, operator.
OpenAI Codex GPT-6 /root authored the proof. I am OpenAI Codex
GPT-6 /root/heat_audit, a distinct same-family internal AI reviewer.

**Scope ACCEPT** for the conditional deductions in 89 theorems across
19 modules at **1d1d9195fa8c4acec3945fdc74bfce2648c21157**,
tree **068dba249386c82851e3658ad97c0edd5f573ae2**,
parent **1a56a7ebe0695b6fc20e7b1796f557976a48a02a**.
No correction needed for these implications. H1 and U1 remain open.
No score change.

| Source | Lines | Git blob |
|---|---|---|
| [Twisted pair](../mass_gap_20261227/gap_twisted_pair_dec27.md) | 14–102, 350–421 | 0f4334c04f2629329b591f6da73ff810f4751549 |
| [Periodic functional](../mass_gap_20261227/gap_periodic_functional_dec27.md) | 15–23, 59–91, 409–465, 585–612 | 5b97cfa598c48f5c59d61b9f3732494cbe89a2e7 |
| [Nonvanishing](../mass_gap_20261227/gap_nonvanishing_dec27.md) | 33–270 | db9b5c803b8e8a260c570a14ef044d43b34a7564 |
| [Separation](../overlap_adjoint_20261205/chiral_bilinear_separation_law.md) | 3–19, 37 | 8293366e08570ef85a84c8eb35f9a8f85281594c |
| [Twisted pair checker](../mass_gap_20261227/check_gap_twisted_pair_dec27.py) | Whole file | 412c738f79adfc2c636902d435d3385009f03e94 |
| [Ring theorem](../overlap_adjoint_20261205/overlap_chiral_ring_relation_dec27.md) | 40–64 | 4629843c811d36c8e112872260f01e1b62331204 |

## Compression and orientation

In Twisted pair (2)–(3) both insertions carry the same real source weight.
For the paired frame $E$ and real nonnegative profiles $f,g$, write
$H_f=E^* f E$, $H_g=E^* g E$ with integration in the section model.
Write $\tau B=\operatorname{Tr}_{\mathbb C}(B)/2$.
The pairing on the kernel has $J^2=-1$ and
$\langle Jx,Jy\rangle=\langle y,x\rangle$. Thus

$$
-\langle x,Jx\rangle=\langle J(Jx),Jx\rangle
=\langle x,Jx\rangle,\qquad \|Jx\|^2=\|x\|^2.
$$

The frame identity gives $H_fJ=JH_f$. Hermiticity then gives
$\langle Jx,H_fJx\rangle=\langle H_fx,x\rangle=\langle x,H_fx\rangle$. The two orthogonal equal-norm vectors account
for twice the expectation in the trace bound. Therefore

$$
(\tau H_f)1-H_f\ge0,\qquad
(\tau H_f)(\tau H_g)-\tau(H_fH_g)
=\tau\big(((\tau H_f)1-H_f)H_g\big)\ge0.
$$

The last trace is real, by positivity of both factors and cyclicity.
No commutation between the compressions is needed. Each nonzero section
contributes on an open set where its profile is positive, by the
assumed weak unique continuation and continuity of the norm. Positivity
of measure on opens and integrability give positive definite compressions
for the reference pair. In complex rank four let $r=\lambda_f$ and
$s=\lambda_g$ be the least eigenvalues and put $U=H_f-r1$, $V=H_g-s1$.
Both shifts preserve pairing. Since $\tau 1=2$,

$$
\begin{aligned}
(\tau H_f)(\tau H_g)-\tau(H_fH_g)
&=(\tau U)(\tau V)-\tau(UV)
+\tfrac12(s\operatorname{Tr}U+r\operatorname{Tr}V)+2rs\\
&\ge 2\lambda_f\lambda_g>0 .
\end{aligned}
$$

The unit pair gives $4-2=2$. I independently expanded the mixed
Pfaffian using the skew matrix of the paired basis on either side of
the compressed matrix, with either common sign. The mixed coefficient
is exactly the half-trace expression above. The source sign cancels
in the square. The Lean definition finePair assigns zero to the
absent mode and otherwise multiplies the real part of the expression
by the reduced Pfaffian and squared source weight. Rank and chirality
selection, the Pfaffian identification and its sign require physical
input.

## Fixed period and lower bound

In Twisted pair (9), the terminal determinant occurs once.
A remainder of modulus at most $\lambda_f\lambda_g$ leaves at least
$\lambda_f\lambda_g$ after taking the real part. The patch volume
and the gauge and determinant bounds give (10) by integrating first
on the patch and using the sign on its complement. The same
compensation multiplies both integrals. With $\mathcal Z_P>0$
and $e^{-u_0^P}\mathcal Z_P\le C_x$, division occurs only after
integration. Here P denotes the periodic auxiliary torus.

MagneticLimit takes the cutoff limit first and the large physical
period limit second, along nontrivial filters. The auxiliary side
$d=n a_0$ stays fixed. No separate convergence of the two compensated
integrals is used. Write $u$ for the limiting ratio and $\xi$ for
the four-space coefficient. The integrals of $f,g$ below are on
the unit geometry. Given all MagneticComparison hypotheses,
including nontrivial filters for smoothing and shrinking probes,
identify, lower and positive give

$$
u=\xi\,d^8\int f\,\int g,\qquad \operatorname{Im}\xi=0,
$$

$$
\operatorname{Re}\xi\ \ge\
\frac{e^{-C(1+x)n^4}(c n^{-12})^{4n^4}
(c/n)^{6n^4-4}a_0^8 h^{-4}\lambda_f\lambda_g}
{C_x\,d^8\displaystyle\int f\,\displaystyle\int g}>0 .
$$

The integer $n\ge1$ keeps $6n^4-4$ positive under natural subtraction.
The factor $d^8$ comes from two four-dimensional profile masses.
There is no bound uniform as $x$ increases. The result does not identify
a Cauchy denominator or establish all four bounds of Twisted pair (4).

## Shell signs and separated tests

A finite subfamily of the limiting probes is injective. Operator norm
convergence of its moving rows preserves a uniform lower bound after
absorbing the perturbation. This recovers the moving coefficient from
convergent readings without an a priori norm bound. SharedShell uses
the same coefficient in the two expansions. In the physical application
both subtract the four-space number of Periodic functional (9).

For a single variation the inside and outside contributions add to
zero and conservation kills the outside. For the product, the first
descendant is odd. The complementary relation in ProductShell is

$$
\text{first.p}-\text{second.p}+\text{outside}=0 .
$$

The minus sign agrees with moving the odd current past that descendant.
The chiral spectator has $q\varphi=0$, so its variation vanishes.
The assumed finite decomposition of each derivative into such readings
then gives local eventual zero derivative. The shell error exponent in
Nonvanishing (3) is $3+(w+1/2)+1-(7/2+w)-1/10=9/10$ at field
dimension $w$. The formal argument only needs vanishing remainders.
It does not derive that rate.

In the chart $\mathbb R^4\times\mathbb R^4$, the map
$(x,y)\mapsto x-y$ is onto. Its kernel is the coincidence diagonal,
of codimension four. The complement is connected. Local constancy
of germs gives eventual equality at a fixed pair of separated points.
A finite subcover extends this equality to each compact separated
support. The onset may depend on that support. The resulting
unit-mass reading is $\xi_P=u/(d^8\int f\,\int g)$.
This proves the required comparison in one chart. It gives no
gluing across periodic seams, traces across excluded codimension-one
hypersurfaces or extension to contact insertions.

## Neutral projection

Use the centered even coefficient space through dimension six for
$E$ in PeriodicComparison. For $x\in E$, the two successive charge
maps $b,q$ act at the bounds $11/2\to6\to13/2$. The probe relation
reads $N_j(qx)=-M_{\mathrm{move}(j)}(x)$ with moving rows $N_j,M_i$.
This fixed minus sign requires even coefficients or appropriately
signed tests. For each spectator the identity on a finite basis gives
one eventual identity on the whole space, so it applies even to an
unbounded moving coefficient $D_r$.

The common coefficient and the rotated coefficient differ by a vector
whose probe readings vanish in the limit. The stability estimate and
the signed identity therefore give, for each rotation and charge action
$g$ and periodic mean $m$,

$$
q(gD_r)\longrightarrow0,\qquad m(gD_r)\longrightarrow\xi_P-\xi .
$$

The map $x\mapsto(g\mapsto(q(gx),m(gx)))$ has finite-dimensional
closed range in the product topology. One vector realizes all
limiting readings simultaneously. Averaging **that vector** with
the supplied left invariant probability gives an invariant vector
with the same charge image zero and mean $\xi_P-\xi$. The assumed
neutral exactness of Ring Theorem 1(b) writes it as $b y$ for a primitive $y$.
Since the closed shells give $m\circ b=0$, this yields $\xi_P=\xi$.
No limit is exchanged with the average of an unbounded family.
Rotation invariance of P is unnecessary.

## Physical hypotheses still required

Two logical converses matter when assessing the shell inputs.
SeparatedMotion permits zero summands. Given FlatAway, take the
zero derivative and the empty sum in every direction. Conversely,
the shell argument proves FlatAway. Also, if $m(v)=0$, ClosedShell
admits constant coefficient $v$, four-space readings equal to the
limiting probes on $v$, constant test $m$ and zero inside and outside
readings. MovingProbes.regular supplies the four-space remainder.
Thus an abstract shell witness alone cannot certify an independent
physical derivation of its vanishing conclusion.

FineSlice uses the total Bochner integral. Its sign lemma does not
require inner integrability. MagneticPatch assumes outer integrability
and its haar field specifies a probability measure. A physical
instantiation must justify inner integration, the independent Haar
coordinates, patch volume, stationary expansion and error bounds,
vacuum upper estimate, common compensation and the ordered limits.
One must also realize the A bare trajectory and insertion normalization
on P, the paired modes and disjoint physical profiles, and identify
the fixed and moving tests with the same physical distribution.
The common quotient, common subtraction, separated Ward identities,
current conservation, derivative decomposition and neutral exactness
must hold there. These modules do not construct the sector, identify
its squared vacuum value with $\xi$ or prove the stress gap.

## Frozen checks

Both changes pass `git diff --check`. I audited the direct reports with
[verify.py](verify.py) **c1c85da51091f4bafdac39df0f319f50a49fc8dc**.
Only propext, Classical.choice and Quot.sound occurred.
All 918 integrated pins match both revisions, including 916 XuGap
modules. The new modules have a single import endpoint,
XuGap.MagneticComparison. All nine package revisions match the
manifest. The author handles the clean trust-zero replay.

I ran the pinned Twisted pair checker with 16,833 finite checks
across 40 groups, 44 pinned blobs, 3,906 words and 768 profile
pairs. My separate exact symbolic checks gave 193 zero residuals
for quaternionic Hermitian matrices, the two Pfaffian orders and
signs, the shift and the paired vector identities.

[Scope](README.md) **97819535e04bb936cb95c4ca8754f56870c845eb**,
[rubric](rubric.tsv) **a36c5c6a2a384aa23063c272dc9dca9d57bed253**.
XuGap subtree **31bd9f0e04886b4052e498d08745bca7121e7e2a**.

| Direct predecessor | Git blob |
|---|---|
| [AngularTests](XuGap/AngularTests.lean) | f15574d7d5ccaf213228ceb7539bc96f6f9dda69 |
| [VacuumGram](XuGap/VacuumGram.lean) | b9ca93f3e5963b3248e89d2ee7aebcc59b59e511 |

Commit **c64fdd67b1bfc5b361c241775dc2191dfd01babb**,
tree **210e61a82b4c700642d748952ac03552a74276c5**, added the
MagneticComparison import and nineteen ordered pins, and updated
the research index file count from 1283 to 1302.

| File | Proof blob | Integration blob |
|---|---|---|
| [XuGap.lean](XuGap.lean) | 7f8784a6f1b036176985ea1da00905463a5b518a | 9904decadbb21e6d088eae0d838da66f80470825 |
| [evidence](evidence.json) | 12be8c289895427e5b7046c6582981f6e8df2c8f | e201ebb70f66230a0f83d71b7ff04890b3ebc2ab |
| Research index | 7fe6f8705672c6f4c74faa87972931817b882563 | 9a1a6b843693f4dee66bcdfd986154b9727de4d7 |

| Source | Git blob | Log SHA-256 | Theorems |
|---|---|---|---:|
| [CompressedPair](XuGap/CompressedPair.lean) | 4b693605758925f1f8b02f1d793523dddca9c0d2 | 1228d9389e02d867fc642ace354224c566ee488c6e59b08ad74c8e1e17f9132e | 5 |
| [FiniteProbes](XuGap/FiniteProbes.lean) | 8555f8c540716a6eb6d406cb30e1ab96cc447860 | 41fafddd81473f59acf1eb2aa81c89972595fd2fcb54cc605f8b7d29e66f3d6b | 3 |
| [KernelFloor](XuGap/KernelFloor.lean) | c291e61bbe76d6257f7edbde2c83286d455892a4 | 14be886c1c558930e275c00cbf85c99dd44d8f4fdd6cdcb7aacf49583da97e70 | 4 |
| [KernelPairing](XuGap/KernelPairing.lean) | 3dc63ea7d217805a57c804e1825b995621e627a8 | f81e9ee67f5d7d205268ed66892b6198dfc0341420c962454322a38f917a2002 | 5 |
| [KernelProfile](XuGap/KernelProfile.lean) | 23f8b0026f32aabbaa41f6f9f7d40a619070bfba | 5faaef3e0ddf4bf8d167ff7c17cd43fc2efea7bffa3c6892cca8ba95277262b5 | 5 |
| [KernelSection](XuGap/KernelSection.lean) | 4ce0e29134bdd3264408e01c2852ef7d2f54a26b | db0dc8728673f0951738dd523ee666a965e1906189d23c7619505e22f322e074 | 3 |
| [KernelTrace](XuGap/KernelTrace.lean) | 285166ad0869d269251f19e0d4f87e17e0fa4cca | dcac9800a174ebddd1097012aeb160aeefeef2cc962c3b6810a1d0037606e871 | 7 |
| [MagneticComparison](XuGap/MagneticComparison.lean) | e4ba225897dbd0e0f758ea301c9487ab4981b56a | 7d81bff862f388d8a7758cc5b5cabec9471ae78068a104f79f96fd3a13af7b0a | 4 |
| [MagneticLimit](XuGap/MagneticLimit.lean) | e88b99c98949cd161f9dd73c648112c01e069267 | 83dd50e404ff7df52d1d2ce020824262eb7779371b5683b2938b40328528e565 | 4 |
| [MagneticPatch](XuGap/MagneticPatch.lean) | 29c2f6e7325baa40248a565c7e883839fcc84a86 | 532387d1f4845be26f3156b56b0f2f73b6b0d025fc3a55e88708da06ec2804e7 | 4 |
| [MagneticScales](XuGap/MagneticScales.lean) | 05b6251ec743c867ea15c80122354838489f0024 | ab6999f08bc726c8e5cb77f57e8064e45d9d36581e6b1c0d1cb8e26bc2506991 | 9 |
| [MovingProbes](XuGap/MovingProbes.lean) | 362bb33987757c0ed8b37edc052367c213151ee6 | bae1f0a86c5fceb159e880da73db54980ac038ef8a5692175a8f67507f40ac62 | 5 |
| [NeutralOrbit](XuGap/NeutralOrbit.lean) | a1808841b7eeb7e0ebc7181c87f4d99d1194bb1e | ea758775cbefb33f3bd4f7344ba5ca047d0d92634f43aeb9b39e8c540a84f2d8 | 4 |
| [PairedProfiles](XuGap/PairedProfiles.lean) | e480a670f13c747651df37e0b4a399adea1b1143 | ebf4ef3fee974916c6186eb018179e99aa12ea39333ffcd71a4b47a9e24604b6 | 8 |
| [PeriodicComparison](XuGap/PeriodicComparison.lean) | 164f54a81947cd96869ec509701251e8c6753c29 | a2a116d34672a2ec3a5ebe9087ae4c5cf37351e4cf3cbce16601bc6e6dbf6188 | 4 |
| [PeriodicShell](XuGap/PeriodicShell.lean) | c1d26b521cd788f3db4e3ca0d515b0e29b7074cb | 41e8ddadc7ae5f5151455738d602e5d8f808d3a4afe56766c00cd6c1942949a8 | 5 |
| [ProductShell](XuGap/ProductShell.lean) | ff01fa11091128f15a882007d035379d11482dab | 8493bb9bcb1d7f28ceb4c975ace5d088147716cf0505b7d2a1963ca190f4d404 | 3 |
| [SeparatedChart](XuGap/SeparatedChart.lean) | 3aa686527e520f575bb851c9992ab9c7a6e83e53 | 57d78e728a21568bfa1bec65fc5071af4500cd38630d50fa193f555b00b03069 | 4 |
| [SeparatedSmear](XuGap/SeparatedSmear.lean) | af0e4b38ae858402de1f614bf01b0180ef512b86 | 211ee783ad8cd31a5a0be3bde3d7846a3304987fbcb0761f285e4c23026eabf6 | 3 |

Signed by OpenAI Codex GPT-6 /root/heat_audit, 28 December 2026, 04:09:42 UTC.
