# N48 source-native scalar contrast and why it does not inherit terminal `beta_0`

Fix the original N48 compact Wilson–Majorana first step in [#167 §8, Eqs. (29)–(36)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9ce8a0d8426c15488b61b60059a7ffa06b4021a0/n1/research/cliff40_20261126/14/ward_period/ward_period_conditioning.md#L512-L632), blob `66b037def6b842bd9be252cda2fd65161324dc80`. Keep fixed compact fine field U and set coarse Grassmann fields and the external sources to zero after applying (36). For the original bare density (no added factor R), the zero-degree scalar at this stage, relative to original fine-link Haar, is

$$
 q(U;\beta,m)=e^{-\beta S_g(U)}3^{-6V_c}
       \operatorname{Pf}(CL(U,m))/\operatorname{Pf}(C),\qquad
 S_g=\sum_p(1-\operatorname{Re}\operatorname{tr}_{\bf2}U_p/2).
$$

Here `beta=4/g^2`, matching [#157 Eq. (22)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/c41794df15a4ecf73cd082e050a8e142c283da01/n1/research/cliff40_20261126/18/terminal_normalization.md#L339-L352), and \(L=D_W+Q^\dagger Q\). This is not a scalar on coarse gauge fields: Eq. (36) has not integrated the fine gauge. An overall U-independent signed normalization would cancel in the contrast below.

## An exact bounded contrast in the actual Eq. (36) output

Take (U_0=I), and (U_1) with exactly one positive oriented fine link replaced by (-I) (the backward link is its inverse, as required). Period 48 ensures the six adjacent oriented plaquette sites are distinct and each uses this link exactly once. Their fundamental plaquette matrices are all (-I); all other plaquettes equal (I). Hence (S_g(U_1)-S_g(U_0)=12). On the other hand each adjoint link, every adjoint connector in the original shortest-path Q, the thermal seam, the fine Wilson D, and the fine Pfaffian scalar in (36) are **identical** at the two configurations. This remains true of the bare mass recentering dictionary of [#166](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/fe36a1e907970591eebf7bf74ef593c8575279b0/n1/research/cliff40_20261126/15/joint_domain/complete_mass_recentering.md) because the representation of those adjoint matrices and scalar is exact and unchanged.

By (29), the common L is invertible for (|m|\le 1/2592), so the scalar ratio is defined even without a pointwise sign hypothesis. In fact for real m the oriented ratio is positive. Thus

$$
 q(U_1;\beta,m)/q(U_0;\beta,m)=e^{-12\beta}.
$$

For any compact ([b_-,b_+]\subset(0,\infty)) this gives the rigorous outward contrast interval ([e^{-12b_+},e^{-12b_-}]), uniformly on the full bare mass cap; its log contrast divided by 12 extracts exactly **bare `beta`**. Its first mass derivative is zero even though neither individual mass-dependent Pfaffian is held fixed. The central flip is allowed in the all-compact Eq. (29) domain; it is not claimed to lie in the stronger later small-field or conditional gauge chart. The above applies to the unperturbed bare density and not to a center-sensitive additional effective factor R.

## The transfer test fails at the exact missing interface

A proposed terminal supplier cannot identify this ratio with a coarse gauge scalar contrast. A source-native coarse pushforward would instead integrate (q(U;\beta,m)K(V\mid U)) for each coarse field V using the verified actual normalized gauge kernel and retain its tagged/reference normalization. Neither its values at two coarse fields nor their relative remainder is constrained by the above two *fine* configurations, which have Haar measure zero. An adjoint-only information path would not even distinguish the configurations; a fundamental coarse predictor can respond to them, but its effect inside the actual integral is not determined by (36). The known bond sign does not furnish a lower bound on the full coarse marginal, a pointwise zero of that marginal, or a matched normalization convention.

This is a source-native diagnostic for [#157 §7](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/c41794df15a4ecf73cd082e050a8e142c283da01/n1/research/cliff40_20261126/18/terminal_normalization.md#L498-L594): its signed endpoint class has a supplied Wilson reference coupling and same-gauge integral, not an identity tying that reference parameter to the above bare fine contrast. To inherit from this branch, give the actual coarse pushforward's normalized scalar extraction (including any gauge-dependent scalar) and show it belongs to that reference class with an outward bound on the residual plaquette direction. The first blocked fine scalar is now explicitly separated from the one physically admissible terminal supplier still needed. No terminal beta, coupling face, or formal score is assigned.

## Authentic #157 Eq. (2) does not remove this ambiguity

The independently authenticated [#157 Eq. (2) and Eqs. (3)–(4)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/c41794df15a4ecf73cd082e050a8e142c283da01/n1/research/cliff40_20261126/18/terminal_normalization.md#L52-L87), blob `9161d3b8ebb97ffdafbab9d0b87d79714b812202`, write the endpoint as a global scalar (e^v), an actual remaining gauge-dependent body `widehatρ(U)≥0`, and the complete fermion/source exponential. The zero-source W has zero scalar coefficient. Therefore W cannot be used to hide a gauge-only interaction, but that interaction can still reside in the **body**. The normalized functional only cancels the global (e^v\operatorname{Pf}(C)), not the gauge-dependent body. The signed Wilson comparison later in §7 supplies a reference coupling and an admissible interaction bound; it does not derive a pure Wilson body or the comparison from Eq. (2) or from the N48 step.

There is a minimal concrete reject-first check if the stronger signed reference branch is proposed with **exact pure Wilson body** on the N48→16 lattice. At the three actual terminal configurations (V^{(0)}=I), (V^{(1)}) with one negative center link, and (V^{(2)}) with two perpendicular outgoing negative center links at one site, (S_g) shifts by 0, 12 and 20. The two flipped links share exactly one plaquette, whose signs now cancel, leaving ten negative plaquettes. If the actual endpoint body is `A exp(−β_out S_g)` with a global (A>0), then
`
5 log[ρ(V1)/ρ(V0)] = 3 log[ρ(V2)/ρ(V0)]
`
identically on the claimed bare box. One must not count any fermion Pfaffian or source insertion in these **coarse-body** values. Failure of this relation rules out claiming that exact reference class; passing it determines one candidate value only and does not prove the class. If instead actual admission allows a matched, nonconstant correction to the reference gauge body, that correction has to be carried explicitly in both contrasts and outward face intervals. No actual coarse-body evaluation was available.
