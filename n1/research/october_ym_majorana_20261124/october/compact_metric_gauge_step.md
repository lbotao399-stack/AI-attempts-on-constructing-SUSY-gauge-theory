# The October gauge reset on compact families

Li Botao, human operator. OpenAI Codex, derivation and Lean proof. Input for PR #53 is `dd8b8f0bfa02826bef7d94f874f9f5609e1be24b`. The pure Wilson supplier is from the October submission at `3456e5e75cf8d4cd558955a5c7638fba2d68f464`. The compact-domain and mass conditions for the Wilson–Majorana route are those of note 14. [October route, note 14 §4.3](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/cfdabc5d342474f46eaf425c24367afaa7c2d2e3/n1/research/october_recovery_20261125/14_coupled_shooting.md#L293-L304) · [W6, B08 and C16](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/120)

**One step on the original run.** Fix the simple gauge group, a positive penalty, the published `Independent.fundedRun`, cutoff $N$, period label $n$ and level $m<N$. Let $Q$ be a family of its level-$(m+1)$ representations parametrized by any nonempty compact metric space. Assume each input satisfies the October `Lives` conditions, its inverse coupling lies in the original band, and the family satisfies the five fields of `Curve` in the parameter topology. Those fields require continuity of the inverse coupling and vacuum scalar, common regular and forced dictionaries, and continuity in the source's weighted activity deviation. There exists a level-$m$ family $z$ with the same five properties. At every parameter $i$ its complete density satisfies the October push identity and both original inequalities:

$$
\begin{aligned}
(z(i)).\mathrm{eval}
 &= (B.a.\mathrm{clock.op}\ m\ n).\mathrm{push}\big((Q(i)).\beta,(Q(i)).\mathrm{eval}\big),\\
\big|(z(i)).\beta-(Q(i)).\beta-B.\mathrm{kin}.\alpha(N,m)\big|
 &\le \mathrm{width}(B.a,m,R.\mathrm{kit.post}),\\
(B.a.\mathrm{budget}(m).\mathrm{threshold})^2\,
\big|(z(i)).\beta-(Q(i)).\beta-B.\mathrm{kin}.\alpha(N,m)\big|
 &\le \mathrm{forecastE}(B.a,m).
\end{aligned}
$$

Here $R$ is the funded run and $B=R.\mathrm{alloy}.B$ is its directed gauge step. The proof also returns the retained next-step relation, coarse `Lives` and the forced-activity bound in `Move`. Every continuous choice of the bare inverse coupling in the finest band has a Wilson starter on this same run. [Funded starter and step](OctoberFundedCompactStep.lean) · [Original move](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/PCalc/Band.lean#L49-L59)

**Construction.** On a nonempty compact subset of the real line choose any member for the anchor in `Roof.arches`. Apply `Rain.topped` to this compact set. Its one truncation gives both bounds at all its parameters and sites. At this truncation `sprint`, `varnish` and `blinking` supply the density identity, local estimates and comparison of the same activities. Specializing to the closed interval with its left endpoint recovers the precise declaration type of `Rain.glazing`. [Real compact supplier and original specialization](OctoberCompactOffering.lean)

For a nonempty compact metric parameter space take a continuous surjection onto it from the real Cantor set. Choose the guides and the identifications of their dictionaries on the target before pulling them to the cover. The constructed source at a lift $x$ is exactly the source at its parameter value. Indeed the October map `latch` fixes each $x$ on the cover, and the functions `timbres`, `ornament` and `insight` then use the same guide and coupling at every lift of that value. Choose a single vacuum fee per fiber using one representative. The pointwise density identities hold with this fee. Unfolding `Return.result` gives equality of the complete coarse representations on each fiber. [Factored activities](OctoberCompactDescent.lean)

The cover map is closed. Both scalar coordinates descend by the quotient property. For each positive activity tolerance, the deviation condition holds in a neighborhood of every lift of the base point. The complement of the union of these neighborhoods is closed in the compact cover. Its image is closed and misses the base point. On the complementary target neighborhood every lift satisfies the tolerance. This proves the original activity continuity. It applies in particular to disconnected compact subsets of the coupling–mass plane. [Lean descent](OctoberCompactGaugeStep.lean) · [Independent scope review](compact_metric_gauge_review.md)

The [connected continuation proof](connected_compact_gauge_shooting.md) iterates this step on its retained compact domains. At each finite cutoff, a single connected set of valid gauge histories projects onto every external parameter and every coarse target in the original interval.

**Two corrections.** At each external parameter take a mass interval $[l,u]$ and a gauge interval $[a,b]$, fixed throughout the family. Let $F(m,v)$ and $G(m,v)$ be the gauge and mass residuals at mass $m$ and gauge correction $v$. Assume each obeys October's scalar response in its own dial with the other coordinate as parameter. If each residual brackets zero at the two faces of its dial for every value of the other dial, the original scalar solver supplies continuous roots $v=d(m)$ and $m=e(v)$. Then

$$
F(m,d(m))=G(e(v),v)=0,\qquad
l-e(d(l))\le 0\le u-e(d(u)).
$$

A fixed point $m=e(d(m))$ solves both equations. For uniqueness and continuous parameter selection, let $\kappa,\nu>0$ be the lower secant gains in the gauge and mass dials. Bound the variation of $F$ in mass by $K$ times the mass change, and that of $G$ in gauge by $L$ times the gauge change, with $K,L\ge0$. For two trials at the same external parameter, $\Delta$ denotes second minus first. When $\kappa\nu>KL$,

$$
\begin{aligned}
|\Delta v|&\le\frac{\nu|\Delta F|+K|\Delta G|}{\kappa\nu-KL},\\
|\Delta m|&\le\frac{L|\Delta F|+\kappa|\Delta G|}{\kappa\nu-KL}.
\end{aligned}
$$

These follow by eliminating $|\Delta m|$ and $|\Delta v|$ from the two scalar inverse estimates. For every fixed legal pair require continuity of both residuals in the external parameter. Evaluating them at the old root as the external parameter varies makes both right sides tend to zero. This proves continuity of the unique simultaneous zero on any parameter space with the stated uniform constants. The affine system in the review attains both bounds. [Formal two-dial proof](OctoberCoupledResponse.lean) · [Independent review and singular example](coupled_reset_review.md)

The funded compact-family theorem supplies the pure gauge move. Applying the two-dial theorem to the interacting Wilson–Majorana step still requires the signed physical residuals, their four face inequalities, and admission of the generated gauge and fermion activities on the same compact family. The new [signed plaquette tuning](funded_isotropic_tuning.md) solves microscopic gauge equations at fixed bare mass. The mass faces require control of the additive mass shift on the shrinking windows of note 14. [W4/W5 comparison](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/131) · [Physical Ward conditioning](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/167)
