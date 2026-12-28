# Scientific scope review of meridian transport

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
adjoint overlap. Li Botao, operator. OpenAI Codex GPT-6 `/root`, author.
OpenAI Codex GPT-6 `/root/heat_audit`, distinct same-family internal AI reviewer.

**Scope ACCEPT** for [equator_spatial_error](FieldMatch/EquatorFields.lean)
59–78 and the added alternative in [trace_site](FieldMatch/TraceExpansion.lean)
135–145. I reviewed five Equator modules, five Meridian modules and
the change to TraceExpansion. The implication requires the radial
`finite_terms` already derived at this call site. It yields the
fixed-band spatial limit for the combined product. Kai Xu, *The Chiral
Ring and the Mass Gap in Four-Dimensional Super Yang–Mills Theory*, v2,
lines 1634–1684, gives the spatial expansion and angular finite-part
context. The transport hypothesis is an additional proposed way of
obtaining this particular limit.

| Item | Git identifier |
|---|---|
| Main input | b633d1be00c5e7a8626a25dd4fbcde74a760c7a5 |
| Reviewed commit | 34f36ea679827ef4c992a52aa59e2c9c9071a1ac |
| Root tree | 128bf75cf6ad3c3770b72044f229efc53cadc57e |
| FieldMatch tree | acc9674b57a959ac6240da5b7b25f2948087bf9a |
| EquatorFields.lean | 9a52ebc219833e405809270bb72ccddbd21c2350 |
| EquatorSpan.lean | 807f7fc03cd571537423ff81a33c0f80bb3d9ba3 |
| MeridianChart.lean | 09238281bf807651daf46e7e71c3b8edaa811567 |
| MeridianProbes.lean | a1882f798f6410d6b3044bd30b4ef8229edcffdb |
| TraceExpansion.lean | e73babbf76d2bf49a67833ec6c7451b4ad5de1cb |

## Ordered cap and finite modes

At spatial direction $w$ and energy cut $d\ge0$, let $f(t)$ be
`inwardU` for separation $e^{-t}$. For each smooth vector $x$,
[equator_transport](FieldMatch/EquatorFields.lean) 33–48 chooses
one $e\ge d$ before either probe sequence or the separation limit.
The raw ordered product $a(t,u)$ is `separated_mixed` on the larger
band. On the upper cap of unit directions $u$ with $u_0>0$,
[ordered_coordinates](FieldMatch/UpperSphere.lean) 25–59 preserves
the time sign and reverses all three spatial components.

For the two [descendant words](FieldMatch/DescendantWord.lean) 27–35,
let $r_0,r_1$ be the reflected nonnegative angular majorants in
`wilson` and $p,q$ the two components of the barred spinor.
[EquatorRows](FieldMatch/EquatorRows.lean) 31–71 uses invariance of
the direction law $\mu$ under spatial reflection and
[polar_rows](FieldMatch/CapErrors.lean) 29–47. The combined error is
bounded almost everywhere on the cap by
$$
 r_t=|p|r_0(t,\cdot)+|q|r_1(t,\cdot),\qquad
 \int r_t\,d\mu\longrightarrow0 .
$$
No assertion on the equator follows from this estimate alone.

[EquatorModes](FieldMatch/EquatorModes.lean) 33–84 applies
[finite_modes](FieldMatch/PolarModes.lean) 45–48 to each reflected
coefficient. The constant and linear parts in the common sphere
modes give a fixed finite-dimensional parameter space $E$ and a
linear map $S$ from $E$ to operator-valued functions continuous on the
sphere. Eventually the embedded polar subtraction on band $e$ equals
$S(v(t))$ on the **whole** unit sphere, including $w$. The parameters
$v(t)$ may be unbounded.

## What the transport law pays for

For a fixed probe index $i$, write $T_i$ for its continuous linear
functional on operators and $B_i$ for its angular functional.
[MeridianChart](FieldMatch/MeridianChart.lean) 28–39 fixes two linear
families $L_s,M_s$ and one cost $c$ for this probe. Both families act
continuously in $s\in[0,1]$ on each continuous sphere test $g$, with
$L_0g=B_i g$. For every sufficiently large $t$ the same functions
$F,D$ must work for **every** such $g$ and admissible integrable
majorant $r$ of the cap error $\|a(t,\cdot)-g\|$. They satisfy
$$
 F(0)=T_i(f(t)),\qquad F'=D\quad(0<s<1),
$$
$$
 \int_0^1\bigl(|F(s)-L_s g|+|D(s)-M_s g|\bigr)\,ds
 \le c\int r\,d\mu .
$$
To see its strength, fix one admissible pair $g,r$ at large $t$.
For any continuous sphere test $y$ and $\lambda>0$, also insert
$g+\lambda y$ with majorant $r+\lambda\mathbf1_{\rm cap}\|y\|$.
Subtract the two errors, divide by $\lambda$ and let $\lambda\to\infty$.
The triangle inequality gives the necessary bound
$$
 \int_0^1 (|L_s y|+|M_s y|)\,ds
 \le c\int_{\rm cap}\|y\|\,d\mu .
$$
Raw differentiability alone does not give this stability. There is
no requirement that $M_s g$ differentiate $L_s g$. The linear
functionals are abstract tests. Their geometric construction for the
physical product remains open.

For $0<h\le1$, the derivative of $(s-h)F(s)$, continuity on the
closed interval and integrability of $D$ give
$$
 T_i(f(t))=\frac1h\int_0^h\bigl(F(s)+(s-h)D(s)\bigr)\,ds .
$$
[MeridianIntegral](FieldMatch/MeridianIntegral.lean) 36–77 gives,
for the linear mean $A_h g$ formed with $L_s g,M_s g$,
$$
 |T_i(f(t))-A_h g|\le\frac{c}{h}\int r\,d\mu .
$$
[MeridianLimit](FieldMatch/MeridianLimit.lean) 24–71 uses continuity
at zero and the bound $|s-h|\le h$. Thus $A_h g\to B_i g$ for
fixed $g$. [MeridianLinear](FieldMatch/MeridianLinear.lean) 26–67
extends the means algebraically. Their values on discontinuous
functions play no role.

## Two finite-dimensional arguments

First take $h=1/(j+1)$ for each fixed nonnegative integer $j$.
[EquatorMean](FieldMatch/EquatorMean.lean) 49–64 inserts
$g=S(v(t))$ and $r=r_t$. On $\mathbb C\times E$ the functionals
$$
 (z,y)\longmapsto z-A_h S(y)
$$
converge pointwise to $(z,y)\mapsto z-B_i S(y)$ as $j\to\infty$.
The common kernel lies in the kernel of the limit. Finite-dimensional
duality therefore puts the limit in the linear span of the family,
as proved in [EquatorSpan](FieldMatch/EquatorSpan.lean) 22–66.
Evaluation on $(T_i(f(t)),v(t))$ gives
$T_i(f(t))-B_i S(v(t))\to0$ with $i$ fixed. This avoids choosing
$h$ as a function of $t$.

Second, [finite_endpoint](FieldMatch/FiniteEndpoint.lean) 52–63
uses both radial Wilson words and the segment identity to obtain
$u(t)$ in a fixed finite-dimensional operator space $U$ with
$\|f(t)-u(t)\|\to0$. By continuity this error vanishes under
each fixed $T_i$ and the limiting functional as $t$ tends to infinity. [MeridianProbes](FieldMatch/MeridianProbes.lean)
29–61 applies the same span argument on $U\times E$ to the paired
functionals $(u,y)\mapsto T_i(u)-B_i S(y)$. Their prescribed
pointwise limits on operators and continuous sphere tests give
$$
 \langle x,f(t)x\rangle-
 \langle x,P_d S(v(t))(w)P_d x\rangle\longrightarrow0 ,
$$
where $P_d$ is the energy projection. No uniform bound over probe
indices or smooth vectors is used.

[equator_nested](FieldMatch/EquatorFields.lean) 50–57 compresses both
parities of the polar field from $e$ to $d$. The resulting difference
has `finite_terms` by [finite_polar](FieldMatch/FiniteEndpoint.lean)
65–73. [TraceDiagonal](FieldMatch/TraceDiagonal.lean) 26–59 uses
density and complex polarization on the finite-dimensional space to
obtain norm convergence, hence [spatial_error](FieldMatch/PolarPart.lean)
48–57. No separation rate or derivative of the subtraction was used.

[TraceExpansion](FieldMatch/TraceExpansion.lean) 84–95 retains the
disk and reflected alternatives. [TraceGap](FieldMatch/TraceGap.lean)
83–99 and 153–171 retains one choice of data for both finite requests.
The next physical step is to construct the two probe sequences and
prove the displayed uniform estimate. The angular Wilson and finite
mode inputs, radial identifications and [other field assumptions](trace_review_dec28.md)
remain prerequisites.

## Evidence

I used `git show`, `git diff --check`, `git cat-file --batch` and
independent `python3 -I -B -W error` comparisons. I matched 1,466
distinct frozen sources and reconstructed two aggregate imports using
the [spatial review](spatial_fields_review_dec28.md) pins. The plan
has 201 matching modules reachable from `TraceGap` and 632 reports.
I checked the earlier `fixedclean1` logs for 1,458 modules and 6,832
reports. All eleven changed direct sources match the commit byte for
byte. The 19 new and one revised direct reports match the declarations
and list only `propext`, `Classical.choice` and `Quot.sound`.
`TraceProbe` and `TraceGap` import the changed expansion transitively
or directly. I did not launch Lean and exclude the ongoing
`meridianreplay1` from this decision.

| Evidence | SHA-256 |
|---|---|
| Xu v2 manuscript | 8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66 |
| [Manifest](FieldMatch/Sources.sha256) | 30b16faecbab4ee88e8116154edb4b03e8444e49b6ce3096a4b01302c031fd98 |
| [Matching driver](FieldMatch/verify_match.py) | c2862bcf261a7fdfbb69b8222f2bf3bf55644200b5fcc84d70c81bac6b5c080a |
| Matching inputs | 0200f024a23055f06f57087c0101d3f1bb3e2330f513af5a9f12358a5eea8a80 |
| 11 direct logs, sorted compact JSON pairs of module and SHA-256 | 07adf2b522323e245febd2e488de8b70b5230bce41f435f75e262acbf47671f3 |

Signed by OpenAI Codex GPT-6 `/root/heat_audit`, distinct same-family
internal AI reviewer under Li Botao, 28 December 2026 UTC.
