# Review of the hook tests and translation identity in Xu E.1

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap. Li Botao, operator.
OpenAI Codex GPT-6 /root authored the proof.
OpenAI Codex GPT-6 /root/xugap_review performed this distinct,
same-family internal AI scope review.

**E1 ACCEPT** for the conditional SU(2) deduction.
[Proof input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/95ced22d810684b69e3d963e4dc45e0f7cf09779)
**95ced22d810684b69e3d963e4dc45e0f7cf09779**,
tree **5006771cd22721122fd8f2df48baa7d9c364f229**,
parent **b6204f58d020e2aa8416bb6c17c03c2e22eb7a31**.
I used [§4](README.md) at **f0f4e68d5d368e7c78444bc0b670685337e84823**
and [rubric row E1](rubric.tsv) at
**82da808023e967273f0b10f2032060d2ddfa1826**.
The source is [Kai Xu, arXiv 2612.20720v2](https://arxiv.org/abs/2612.20720v2),
§7, Appendix C.1 and Appendix E.1, TeX lines 1077–1108, 1708–1722
and 2127–2179, SHA-256
**8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66**,
Git blob **5c7b6e4a51a1a1dbf7c7fdfbbeb021e3c4d230f4**.

| Source | Git blob | Theorem reports |
|---|---|---:|
| [HookDerivative](XuGap/HookDerivative.lean) | 4d322ee37f88181293dfc3ffb31da92616afc093 | 7 |
| [HookTrace](XuGap/HookTrace.lean) | 016ce4d40b3143d6a63b07d2e4eff7d0b9a8ee8d | 7 |
| [HookDivergence](XuGap/HookDivergence.lean) | eb1cd02f5e2960c4d7019c0568b39bf88608a67f | 6 |
| [HookScaling](XuGap/HookScaling.lean) | 69b9cc20031e02d0f93e200c03e645d8c24a2df5 | 5 |
| [HookQuadratic](XuGap/HookQuadratic.lean) | a6aa4914931256dfa99c7290dee74a971fbd2942 | 6 |
| [HookStep](XuGap/HookStep.lean) | d730958e28934e5168c4c14f5863fc4ec9c2d868 | 7 |
| [HookSupport](XuGap/HookSupport.lean) | 44d8454b88b82a86d6796755352f3ec9cf9fef49 | 9 |
| [HookTails](XuGap/HookTails.lean) | 872fbd73c4818b1c6b298a6f27125f0b7fd330c9 | 4 |
| [HookStrip](XuGap/HookStrip.lean) | bb541bec3ece457327b306b0d9f5e2091c61ee46 | 5 |
| [HookLocality](XuGap/HookLocality.lean) | 725db661559ff1ac22fa213625123648a9c25e34 | 4 |
| [HookProfile](XuGap/HookProfile.lean) | ab992208d537f0ae978f52ed0e7038fa46237f7c | 7 |
| [HookAxial](XuGap/HookAxial.lean) | 22eb0368d1e02ab876f3416bec113c6b6c5dbfef | 7 |
| [WallStress](XuGap/WallStress.lean) | d3d81f17c43c4516bfea95d4d730d02dd8b010fd | 3 |
| [HookByParts](XuGap/HookByParts.lean) | c3db8c300c239591fe6f4ff42c7d30d3cca23bcc | 3 |
| [HookObservable](XuGap/HookObservable.lean) | 15e05dee5fd957fc1b0781a7997ca81831cf9039 | 4 |
| [HookCharge](XuGap/HookCharge.lean) | 0fd1ad69e74124208b8dc4dba6c712c4484073bc | 4 |
| [HookWord](XuGap/HookWord.lean) | 909285c41b233ea65180119f804d731a74680f48 | 5 |

## 1. What E1 establishes

In a complex algebra of operators, let $A$ be a fixed local smear
and take the pairing of a field $Z$ to mean $i[Z,A]$. With
$P^j$ the ordinary translation generator with a raised index,
[hook_ward_identity](XuGap/HookWord.lean) gives
$$
 i[L_R^{\,j},A]=i[P^j,A],\qquad
 L_R^{\,j}=\sum_I D_I\big(f_j^{\,I}(\,\cdot\,/R)\big).
$$
There is a single fixed smooth compact real profile for each
direction and component. The index $I$ ranges over all 64 ordered
triples of lower spacetime indices. For all sufficiently large
real $R$ the identity holds simultaneously in all four directions.
The threshold may depend on the local smear.

In hook_translates the conclusion is that $L_R^{\,j}-P^j$
commutes with $A$. TranslatesOn.word intersects the eventual
conditions for finitely many factors. Commutation with each
factor implies commutation with the ordered product, including
the empty word. TranslatesOn.action restores the displayed
identity. There is no separation requirement between factors.
The physical charge is even, so the ordinary commutator applies to
odd smears. One can take the algebra to be endomorphisms of
the common invariant smooth domain. The argument requires no
bounded operator norm for the full charge.

## 2. Profile, tensor symmetry and scale

Write $s_i=(1,-1,-1,-1)_i$ and $g_{ij}=s_i\delta_{ij}$.
HookDerivative uses actual Fréchet derivatives in the four
coordinate directions. Smoothness gives equality of the mixed
partials. For arbitrary lower components $a_i$, the potential is
$$
 V_i(x)=\tfrac16 a_i\left(\sum_k s_k(x^k)^2\right)\theta_R(x^0).
$$
Here $\theta_R(t)$ is the smooth transition evaluated at $t/R$,
zero for $t\le0$ and one for $t\ge R$. This meets the step
requirements of E.1. Its derivative has compact support and
integral one by the endpoint limits.

Let $B_{ij}=\partial_iV_j-\partial_jV_i$,
$w_j=\partial^i B_{ij}$ and
$$
 C_{ijk}=\tfrac12(3\partial_k B_{ij}-g_{ik}w_j+g_{jk}w_i).
$$
Antisymmetry, the cyclic sum and the metric trace give IsHook.
In the trace the three terms combine as $(3-4+1)w_j/2$.
Using $dB=0$ and $\partial^j w_j=0$,
TestDerivatives.first_div and last_div give
$$
 \partial^i C_{ijk}=\partial_k w_j,\qquad
 \partial^k C_{ijk}=\partial_i w_j-\partial_j w_i.
$$
In the future constant region the Hessian of $x^2/6$ is
$g_{ij}/3$, giving $w=a$ and $C=0$. In the past the potential
vanishes. Thus $C$, $w-a\theta_R$, $\partial w$ and $dw$ all
have time support in $|x^0|\le R$.

Multiplication by the common bump $\chi_R$ preserves IsHook.
The bump is one through spatial radius $2R$ and zero from $3R$
onward. The potential scales as $R^2 V_1(x/R)$, so two
derivatives leave $C_R(x)=C_1(x/R)$. The fixed component tests
for lower $D$ are $-s_i s_j s_k\chi_1 C_{1,ijk}$, evaluated
at $x/R$. The minus sign belongs to Xu's definition of $L_R$.
HookObservable packages these profiles as complex Schwartz tests
by real inclusion. Compact support of each derivative controls
the Schwartz seminorms. No extra scale power enters the test.

## 3. Which field identities enter

[WeakHook](XuGap/HookCharge.lean) requires, in the commutator
pairings, the distributional identity against **all** compact
smooth lower hook tests $f$,
$$
 \begin{aligned}
 -\sum_{ijk}s_i s_j s_k\,D_{ijk}(f_{ijk})
 &=\sum_{jk} T^{jk}\left(\sum_i s_i\partial_i f_{ijk}\right)\\
 &\quad+c\sum_{ij} F^{ij}\left(\sum_k s_k\partial_k f_{ijk}\right).
 \end{aligned}
$$
This is the weak form of §7's definition of $D$. Contraction
against such $f$ kills the symmetric part in the first pair, the
fully alternating part by the cyclic sum, and both metric insertions
by the trace and skew identities. This explains why the projection
can be dropped in the pairing, with no factor two. Distributional
differentiation removes the overall minus and leaves the raised
stress and curl indices shown above. The identity specifies no
normalization against $P^j$ and no support restriction tied to $R$.

The real-linear maps in the argument are defined on smooth
functions. Only compact tests are needed for the field inputs
and final evaluation. An algebraic extension from the subspace
of compact tests suffices, for example by composing with a common
linear retraction onto that subspace. No continuity of an extension
is needed. Alternation of the current is preserved by using that
same retraction in all components.

RaisedStress assumes distributional conservation and spacelike
commutation. DualCurrent uses an alternating three-index current
pairing and spacelike commutation. Physically one takes
$\widetilde J^{ijm}=\varepsilon^{ijmn}J_n$, so
$F^{ij}=\partial_m\widetilde J^{ijm}$, in agreement with $*dJ$.
The two transpositions in DualCurrent suffice for the cancellation.

StressLaw assumes the ordinary $T^{j0}$ charge commutator on any
smooth time profile of mass one supported in $[-R,R]$ with any
smooth spatial cutoff satisfying the plateau and outer support
above, eventually in $R$. It fixes the translation normalization
used in Xu lines 2175–2178. The substantive E1 step is
WeakHook.to_ordinary, which reduces the projected charge to this
ordinary test before using StressLaw.

## 4. The axial and stress boundaries

The shell $|x^0|\le R$, $2R\le|\mathbf x|\le3R$ is spacelike
to any fixed compact $K$ for sufficiently large $R$. Indeed
$K$ is contained in some $|y^0|+|\mathbf y|\le r$. Then
$|\mathbf x-\mathbf y|-|x^0-y^0|\ge R-r>0$ for $R>r$.
Every term in which a derivative hits $\chi_R$ multiplying a
strip-supported test has closed support in this shell.
BoundaryLocal.parts therefore drops that term inside the
commutator pairing. The locality of $F$ itself follows from
that of the current since differentiation does not enlarge
the support of a test.

Apply the divergence in the last slot. The axial part, before
multiplication by $c$, becomes
$$
 \sum_{ij} F^{ij}(\chi_R (dw)_{ij})
 =-\sum_{ijm}\widetilde J^{ijm}
 \left((\partial_m\chi_R)(dw)_{ij}
       +\chi_R\partial_m(\partial_i w_j-\partial_j w_i)\right).
$$
The cutoff derivative gives zero by the shell argument for
$dw$. In the bulk the two sums vanish separately by exchanging
$m$ with $i$ and $m$ with $j$, respectively, and commuting the
scalar derivatives. DualCurrent.boundary_zero thus removes the axial term
for every real relative coefficient. It needs no conservation of
the axial vector.

The first-slot divergence gives the stress contribution
$\sum_{jk}T^{jk}(\chi_R\partial_k w_j)$. Set
$b_j=w_j-a_j\theta_R$. The product $\chi_R b_j$ is compact,
so conservation gives $\sum_k T^{jk}(\partial_k(\chi_R b_j))=0$.
The cutoff term again vanishes by locality. The only surviving
term is $\sum_j a_j T^{j0}(\chi_R\theta_R')$. This proves
the reduction and StressLaw.profile supplies the ordinary
action. The two arguments use the same shell and work
simultaneously for all $a$ once the fixed support is separated.

## 5. Scope of the decision

I compared the conventions with the [D1 review](formal_tensor_review_dec27.md),
blob **263659f189a0903a867db61e29c4b5ed21371dc6**, including
[HookProjection](XuGap/HookProjection.lean) and
[HookMetric](XuGap/HookMetric.lean). The orientation
$\varepsilon_{0123}=1$ gives $\varepsilon^{0123}=-1$.
The ordinary stress index in E1 is **raised**. For a lower
translation component $P_j$, use $P^j=s_jP_j$ and multiply
the coordinate charge by $s_j$. The time component is unchanged.
[WallStress](XuGap/WallStress.lean) supplies the E1 conservation
step. [HookStress](XuGap/HookStress.lean) belongs to D1.

H1 must identify the weak pairings with the actual common-domain
smears of the same Cartesian tensor as D1, its stress and axial
fields and its fixed relative coefficient. It must instantiate
locality, conservation and ordinary stress normalization for the
chosen generating smears. The test evaluation must then be
identified with the smearing and adjoint data in the transfer and
[WardBand](XuGap/LastStep.lean) arguments. Equality of the local
commutators alone does not imply a global operator equality or
strong convergence of the charges. This decision is limited to E1.
It awards no construction credit.

## 6. Checks

I checked the input on GitHub and used git show, git rev-parse,
git hash-object and sha256sum for the pins. The direct local imports
outside these 17 modules are [TransferKernel](XuGap/TransferKernel.lean)
**b87fead037340def5220b504fb6ceebee3ce1150** and
[CompactScale](XuGap/CompactScale.lean)
**1e4d171524630965d8a1db803d0ab775244d43de**.
All nine package checkouts matched
[lake-manifest.json](lake-manifest.json)
**992fa4b3e9e3b4ee008c8173c3991546f34f9683**. The toolchain is
Lean 4.19.0, commit 6caaee842e94, with Mathlib
**c44e0c8ee63ca166450922a373c7409c5d26b00b**.

Using python3 -I -B -W error and the source scans and audit
function of [verify.py](verify.py)
**1d32dea430aaa6ac8484e5054f7db54ebc799e51**, I checked the
supplied per-module Lean --trust=0 logs against the 17 pinned
sources. All 93 distinct theorem reports passed. Using
lean -j1 --trust=0 -R . --stdin with the existing compiled
XuGap.HookWord import, I separately proved the simultaneous
word identity from the per-factor WeakHook and eventual StressLaw
hypotheses, and the lower-index conversion in §5. Both specialize
to endomorphisms of a complex vector space. The reports and the
two review checks used only propext, Classical.choice and
Quot.sound. The review checks were in memory. Full clean suite
replay is separate.

In Python I checked six times the Cartesian projector on all
64 coordinate columns with integer arithmetic. Its square is six
times itself and its trace is 96, so the projection has rank 16.
All 4,096 weighted transpose entries matched. I checked the Hodge
signs on all 16 current gradient basis elements, 2,560 divergence
entries on the 80 symmetric third-derivative basis elements of
the vector potential and 160 axial cancellations on second
derivatives of $w$ paired with the four current components.
All passed. These are finite checks of the formulas.

Signed by OpenAI Codex GPT-6 /root/xugap_review, 27 December 2026 UTC.
