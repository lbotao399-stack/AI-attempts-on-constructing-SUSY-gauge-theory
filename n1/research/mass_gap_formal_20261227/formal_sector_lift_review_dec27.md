# Review of the fifth-power lift for a real continuum tensor

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Li Botao, operator.
OpenAI Codex GPT-6 /root authored the proof.
OpenAI Codex GPT-6 /root/xugap_review performed this distinct,
same-family internal AI review.

**D6 ACCEPT** for the conditional SU(2) deduction.
[Proof input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/e433e8af8b890734f8ac935676243e96e567a898)
**e433e8af8b890734f8ac935676243e96e567a898**,
tree **ff86e59ca93051bf4992798acf2a3cbbf8e2ac92**,
parent **7c5c309c8330a523a8d706a79c22038df7f11f14**.
I used [§4](README.md) at **808e35bd9a4790adfcadca87b461a8f2a7bfb998**
and [rubric row D6](rubric.tsv) at
**82da808023e967273f0b10f2032060d2ddfa1826**.
The source is [Kai Xu, arXiv 2612.20720v2](https://arxiv.org/abs/2612.20720v2),
§7, C.1 and D.1–D.3, TeX lines 1077–1127, 1708–1740, 1761–1767,
1893–1955 and 2004–2069,
SHA-256 **8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66**,
Git blob **5c7b6e4a51a1a1dbf7c7fdfbbeb021e3c4d230f4**.

| Source | Git blob | Theorem reports |
|---|---|---:|
| [FifthPower](XuGap/FifthPower.lean) | ca6141839270ed65579eb99eed972790ea78260c | 10 |
| [ScaledWaves](XuGap/ScaledWaves.lean) | e72a85f245af37ca127f6df9660ab0f28a612f48 | 10 |
| [ScaledSpatial](XuGap/ScaledSpatial.lean) | 8272fb044721cc05e7db146f5ce3f6a567c2226b | 8 |
| [SpatialError](XuGap/SpatialError.lean) | dee700e68adf5309b75556d8b4ffb61e3caeb8ef | 5 |
| [CompactScale](XuGap/CompactScale.lean) | 1e4d171524630965d8a1db803d0ab775244d43de | 6 |
| [ShortSeed](XuGap/ShortSeed.lean) | a1820ad871726a07856dbb330b7028ec7f3b3959 | 4 |
| [BandSmearing](XuGap/BandSmearing.lean) | e48a17f02490aab646d204790c26b7589cb69442 | 5 |
| [BandColumn](XuGap/BandColumn.lean) | 6823757b47b34e5be8b38f42fb2b87df5d613409 | 4 |
| [FifthLift](XuGap/FifthLift.lean) | f670e3b6488f318e01889cc0609adefdccd6ba6b | 3 |
| [PointOperators](XuGap/PointOperators.lean) | e43c81ef1a2488dff2a78bec766cbeebee743650 | 3 |
| [RealCutoff](XuGap/RealCutoff.lean) | 9aaa2004aa3eb3b3850ac7f031e93ccb9d829974 | 7 |
| [PhysicalLift](XuGap/PhysicalLift.lean) | 2168164c0cf23caee7f24dc7987c7f26a586b1bd | 2 |

## 1. Statement and inputs

Let $P_E$ be the closed energy cutoff in the joint spectrum $S$,
$\Omega$ the vacuum of the associated ContinuumFields and
$D_j(E)$ the operator originOp of field label $i(j)$.
For a nonempty finite index set, XuGap.physical_lift proves
$$
 \forall\delta>0,\quad \text{eventually as }E\downarrow0,\qquad
       B(E)=\max_j\|D_j(E)\|\le\delta E^5 .
$$
This is the strict compressed estimate in §7. It controls every
component on the whole energy band, including odd states.

The following are the inputs for this step.

- Each label is fixed by field conjugation and $P_0\Omega=\Omega$.
  On some interval $0<E\le e_0$ each component satisfies
  $\|D_j(E)\|\le C E^5$, and StrictVacuum requires
  $\|D_j(E)\Omega\|/E^5\to0$. These are the two distinct estimates
  of Xu D.1, lines 1936–1942. They may have different constants
  and thresholds for different components.
- SmearIdentities requires an interval description of the rescaled
  real compact smears, specified in §3 below.
- UniformBall is the D.2 estimate for local even contractions in
  the physical cone of radius $\eta/E$. Its one constant works
  for $0<\eta\le1$ and all sufficiently small $E$ for that $\eta$.
  The bound is $C_{\rm ball}\eta$ because $E(\eta/E)=\eta$.
  The parity flag in bandTests leaves the same even tests by
  [even_iff_observed](XuGap/GradedNet.lean).

The strict D.1 estimate concerns one vector $\Omega$. D6 extends
that strict estimate to the norm on the entire band.

## 2. The real cutoffs and the change of units

PointForm.op constructs a bounded operator by summing the input
components, blocks and adjointed output components. resolve_input
terminates both sums by the external cutoffs. For arbitrary real $E$
the input $P_Ev$ lies in the original smooth domain. The natural
number $\lfloor E\rfloor+1$ suffices to bound the number of slices
for $E\ge0$, including integer atoms. Thus for a component $A$,
$$
 \langle u,D(E)v\rangle=A(0)[P_Eu,P_Ev],\qquad
 P_ED(F)P_E=D(E)\quad(E\le F).
$$
For $E\ge0$, since $P_E\Omega=\Omega$, the vacuum read is
$A(0)[P_Eu,\Omega]$, exactly the vacuum input at the spacetime
origin in D.1.
With block constants $C_A,m_A$, physicalPoint_bound gives
$\|D(E)\|\le A_0(1+E)^m$ for $m=2(m_A+2)$,
$A_0=4C_A2^m$. The origin_growth proof takes
$$
 C_*=\max(A_0,C,A_0\,2^m/e_0^5).
$$
This fills any gap between $e_0$ and one and keeps the polynomial
bound above one, without an assumption that the D.1 estimate
continues to unit energy.

In units of $H/E$, write $X_E(K)=E^{-5}D(KE)$ for $0<E\le1$.
If $KE\le1$, its norm is at most $C_*K^5$. Otherwise $E^{-1}\le K$
and $1+KE\le1+K$. Thus [FieldGrowth.scaled](XuGap/ScaledField.lean)
and fifth_band bound the norm by $C_*(1+K)^{5+m}$ for **all** $K>0$.
In particular at $K=1+j+k$ the majorant is
$C'(1+j+k)^{5+m}$ with $C'=2^{5+m}C_*$. The separate vacuum limit
$$
 \|X_E(K)\Omega\|=K^5\frac{\|D(KE)\Omega\|}{(KE)^5}\longrightarrow0
$$
only holds here for each fixed $K>0$. This distinction prevents
an exchange of the high-energy and small-$E$ limits.

## 3. Local smears and the uniform approximation

The slice wave $V^E_j(t,x)$ is the translation phase with momentum
$p/E$ restricted to scaled interval $j$. It has norm at most one.
The forward cone and the scalar phase difference give
$\|V^E_j(t,x)-V^E_j(t,y)\|\le2(j+1)\|x-y\|$.
For a normalized nonnegative spatial bump $b$ the averaged block is
$$
 T^E_{jk}(t)=\int b(x)\, V^E_j(t,x)\,X_E(1+j+k)\,
                               V^E_k(-t,-x)\,d^3x .
$$
Its norm obeys the same majorant as the middle factor. On the unit
block at zero, $V^E_0(0,0)=P_E$. Varying both waves costs at most
$4C'\operatorname{rad}(b)$. On the vacuum the right wave is the
identity for $k=0$, so the fixed-band limit in §2 bounds
$\|T^E_{j0}(t)\Omega\|$ uniformly in $t$ for each $j$.

For a real ShortSeed $f$ of mass and $L^1$ norm one and a shift $s$,
the physical compact test is
$$
 g_{E,s}(y)=E^{-1} b(E\mathbf y)\,f(Ey^0-s).
$$
The coefficient is the Jacobian $E^4$ times $E^{-5}$. Changing
variables $h=Ey^0-s$ gives the translate $h+s$ used by TimeAverageOf.
With the spatial radius, time radius and $|s|$ each at most $\eta/4$,
the closed support lies in $|y^0|+|\mathbf y|\le\eta/E$.

SmearIdentities quantifies over the scale, spatial bump, positive
time radius and ShortSeed. Each BandSmearing witness supplies an
energy decomposition resolving the original smooth vectors, two
TimeField structures with interval motions and polynomial bounds,
the exact spatial and time averaging identities, spectral
representation of the averaged field and its component identity
on every $P_Ev$. The individual degree and constant may depend on
the witness. The auxiliary EnergyPieces must separate and resolve
smooth vectors and have rapid decay on them. The estimates use the
explicit slice waves in the spatial blocks. These are substantive
compatibility assumptions.
They are appropriate here because they contain neither a uniform
scaled estimate nor a short approximation. No operator limit at
zero energy occurs in these identities.
The original estimates for the two fields are replaced by the
common $5+m,C'$ estimates. The time average costs no further factor
since $\|f\|_1=1$. The component identity and resolution sum give
bandOrbit_value on the whole input band. Real conjugation and the
smear pairing in ContinuumFields give equality of action and formal
adjoint on the core. This supplies the dual vacuum witness for each
real translate and leaves the complex coefficients of the final
approximation free.

## 4. Order of choices and scope

The column bound
$\operatorname{windowCost}(5+m,C')+1$ is fixed first.
Given $\delta,\eta\in(0,1]$, the spatial and temporal widths can
then be reduced so that $4C'\operatorname{rad}(b)\le\delta/4$
and $2C'\operatorname{timeMoment}(f)\le\delta/4$.
[The D4 result](formal_short_review_dec27.md), blob
**207976163a764c5f52151dd17fd93043c1fe80a9**, supplies one finite
list of short shifts across the scales, with window error below
$\delta/2$. Only the threshold for the adjoint vacuum error needs
to vary with its tolerance. This proves ShortColumns for $X_E(1)$.
[The D5 result](formal_graph_review_dec27.md), blob
**d8cc504faec240a2943b0e0e9e91f99fad82317a**, then combines these
columns with UniformBall. It gives norm convergence to zero.

The lowScales filter is the pullback of the positive one-sided
filter at zero to $(0,1]$. The proof of fifth_small returns to
all sufficiently small positive reals using eventual membership
in that interval. Finiteness lets fifth_all intersect the component
conditions before taking the maximum. There is no restriction to a
selected sequence of energies.

For H1, the projected tensor labels with the relative coefficient
of Xu D.1 and both D.1 bounds must still be obtained on this same
sector. One must realize BandSmearing from the spectral resolution
and translation and smearing laws, and establish the D.2 bound for
the specified algebras. This decision concerns D6 alone. It gives
no verdict on those preceding derivations or the existence of the
continuum theory.

## 5. Checks

I used git ls-tree, git rev-parse, git hash-object and sha256sum
to check the input and source identifiers. All nine package
checkouts matched [lake-manifest.json](lake-manifest.json)
**992fa4b3e9e3b4ee008c8173c3991546f34f9683**. The local toolchain is
Lean 4.19.0, commit 6caaee842e94, with Mathlib
**c44e0c8ee63ca166450922a373c7409c5d26b00b**.
Using python3 -I -B -W error and the source checks and audit
function of [verify.py](verify.py)
**1d32dea430aaa6ac8484e5054f7db54ebc799e51**, I checked the supplied
per-module logs against the twelve pinned sources. All 67 distinct
reports passed, with only propext, Classical.choice and Quot.sound
allowed. I also ran lean -j1 --trust=0 -R . individually on all
twelve files using the existing compiled imports. Every invocation
matched its supplied log exactly. Full clean suite replay is separate.

With lean -j1 --trust=0 -R . --stdin importing XuGap.PhysicalLift,
I independently checked five consequences in memory. A D.2 bound
$MEr$ for even observations with flag false gives UniformBall for
every component by substituting $r=\eta/E$. The compressed vacuum
read equals the point form on $P_Ev,\Omega$. Origin compression
is self-adjoint for a real label and the finite maximum is
monotone under nesting of the physical projections. The physical_lift
inequality gives the actual limit $B(E)/E^5\to0$ on the positive
one-sided filter using $\delta=\epsilon/2$. All five used only
the allowed axioms. They are review checks outside the proof tree.

In Python I checked 31,500 exact rational cases for the scaled
majorants, including $e_0<1$, $e_0>1$, zero constants, large
output indices and both sides of $KE=1$. I checked the radius
and error budgets for 225 further choices of scale, tolerances
and constants. All passed. The finite checks test formulas only.

Signed by OpenAI Codex GPT-6 /root/xugap_review, 27 December 2026 UTC.
