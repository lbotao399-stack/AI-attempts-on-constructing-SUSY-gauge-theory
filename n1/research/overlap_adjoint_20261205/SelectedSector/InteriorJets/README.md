# Held derivatives of the signed connected series

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap C17–18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author, 31 December 2026 UTC.
[Input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/75d2816cb2918862d06c1e5406e9ee3d7b23e958) · [Proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/8d5e71f2f284982974c59186943174ddbfc0e9bd) · [Internal same-family AI review](REVIEW.md).

## Fixed selected chart

Use [Components §§3–4](../../overlap_occupied_components_dec24.md) and [November (12.6)–(12.9)](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02). The [extension](Extension.lean) of one word gives the held argument and unsplit output values through order $K$. They are globally $C^K$ in the parameter, measurable in the chart point and recover the original argument and ordered coefficients at the center. On a neighborhood common to the chart points, the argument derivative norm at order $1\le k\le K$ is bounded by $RD^k$. The sum over outputs of the value derivative norms at $0\le k\le K$ is bounded by $C^kP$, with $P$ the retained fee.

For edge block $\chi$ and rare ratio $1<d<2$, [before_scale](Bound.lean) chooses $H\ge1$ from $\chi,K,d$. The [rescaling](Scale.lean) cancels $R$ for the two profiles. With the [principal and companion selections](../Guarded/README.md) and unit-ball directions, the sum of norms over picks and outputs at order $e\le K$ is at most
$$
 \left(4HD\sum_{\substack{i\\\mathrm{occurrences}}}
 |\mathrm{guards}_i|+C\right)^eP .
$$
[Multiplicity](Multiplicity.lean) counts every position. Only the simultaneous rare event uses distinct physical representatives outside the old set. [Calculation](Calculation.lean) integrates the actual signed derivatives under the fixed selected law, proves the successive directional derivative identities and recovers the unsplit integral at every order by summing picks. The hard tests, blocked sets and records stay fixed.

## Two cutoffs and the infinite series

At total span $\mathrm{size}$, use rates $D_1(1+\mathrm{size})^p$ and $C_1(1+\mathrm{size})^{p+1}$ for the argument and value. At one site require at least $i+1$ occurrences and $k_0$ distinct fresh representatives. Put
$$
 V_b=(2b+1)^4,\qquad
 \mathrm{hit}=\mathrm{hitCost}\ l\ b\ (M+600)\ (j+(p+1)e)\ (\delta+2)\ \eta .
$$
With the fitted geometry, original anchor, width, Gaussian and owner hypotheses, require
$$
 V_b\,\mathrm{hit}\le1,\qquad \mu\ge0,\qquad
 V_b\,4l^4\exp\left(\mu+\frac{2a_c K_c|\chi|-a_c R^2}{4}\right)\le1 .
$$
[Joint](Joint.lean) bounds the positive integrated tail with union exponent $\delta$, moment $j$ and retained reserve by
$$
 e^{-\mu k_0}\,\mathrm{integralPrice}\left(
 \mathrm{ownerProduct}\cdot(4H_1D_1\,\mathrm{multiplier}(l,M,b)+C_1)^e
 \mathrm{hit}\,(V_b\,\mathrm{hit})^i\right)
$$
with the remaining arguments unchanged. Strict decay requires the first inequality strict and $\mu>0$.

[Series](Series.lean) uses a common neighborhood for **all** words and moment $j+(p+1)K$. Fix an output, a coefficient bounded by `testWeight` and any fixed subset of picks per word. Both adjacent series converge absolutely. At the center, differentiating the signed order-$e$ series along the first direction gives the order-$(e+1)$ series, for $e<K$. The [local bound](LocalPrice.lean) spends $C_1+1$ and the integrated norm of the fixed selected unit. It needs no fresh-event gain. These are real directional identities.

Center equality alone leaves the positive physical derivatives undetermined. Physical extension and plateau data, moving marginal, owner and score derivatives, exceptional lists, seed products and closure of (12.9) on the common generated history remain open. No grade change.

## Verification

Pinned Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35` and Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. Supply an absent stage path outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/InteriorJets
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -u -W error "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

Individual development builds, the staged audit and a fresh empty-stage build passed at trust zero with fatal warnings. Each kernel pass replayed 383 frozen and 46 local modules, 4,854 constants and 1,876 named roots including 87 local. They skipped 31 generated partial recursors. Individual and joint reports agreed, SHA-256 `a212a9758b8b88a003a95f60c8cf850529d709b5c5c0875a47dc7f4bb410f123`. The only permitted axioms were `propext`, `Classical.choice` and `Quot.sound`.
