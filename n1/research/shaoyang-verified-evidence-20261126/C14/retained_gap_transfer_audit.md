# #173/#166: retained integration boundary and a two-way low-mode transfer lemma

Pins: [#173 6f35f9b joint mass/coarse/source domain §§2–5](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/6f35f9b6f6f9a4b23df8cd97ceab08ab6ab3e5f8/n1/research/cliff40_20261126/16/mass_response/joint_mass_coarse_domain.md), [#173 Ward mass tail §§5–8](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/6f35f9b6f6f9a4b23df8cd97ceab08ab6ab3e5f8/n1/research/cliff40_20261126/16/ward_mass_tail/ward_mass_tail.md), [#166 0da305df, original Haar sources and canonical mass dictionary](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/0da305dffe9cd01ba5eab118582ab43154b486f0/n1/research/cliff40_20261126/15/b08_alignment/exact_original_haar_sources.md). These distinguish a positive first-lift body, complete formal retained/source support, and physical signed integration; only the first two are supplied in the joint analytic domain. A projected first Ward jet that vanishes in degree ≥4 before integration does not imply those degrees vanish after a Berezin contraction against the full retained density.

## Sharp structural limitation, on the original bare Gaussian lift

At any compact fine U, set D=D_W(m), L=D+Q†Q, G=L^(-1), M=3(I−QGQ†), h=||Q||. The actual [#167 Eq. (29), (36)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9ce8a0d8426c15488b61b60059a7ffa06b4021a0/n1/research/cliff40_20261126/14/ward_period/ward_period_conditioning.md#L520-L632) ensures Re L≥κ I with κ=1/2592 on the stated cap. No assumption Re D≥0 at negative m. For such data the **physical small singular values cannot be removed by the positive first lift**:

    M Qv = 3 Q G Dv;
    D G Q† w = (1/3) Q† M w.

For unit fine v with ||Dv||≤ε<κ, Re L implies ||Qv||²≥κ−ε; hence the tagged retained unit vector Qv/||Qv|| has residual bounded by

    ||M Qv|| / ||Qv|| ≤ (3 h/κ) ε / sqrt(κ−ε).

For unit retained w with ||Mw||≤δ<3, QGQ†w = w−Mw/3, so ||GQ†w||≥(1−δ/3)/h. The normalized corresponding original vector has residual

    ||D GQ†w||/||GQ†w|| ≤ h² δ / (3−δ).

These statements compare actual singular vectors at each original field with no spectral decomposition of a signed measure. They extend to spectral subspaces on which D or M has the respective operator residual bound: Q or GQ† is injective there by the same lower norms, so min–max yields the corresponding singular-value counting bounds. In particular ker D and ker M are isomorphic through Q and GQ†, with inverse restrictions since GQ†Qv=v when Dv=0 and QGQ†w=w when Mw=0. If D is invertible, exact inverse M^(-1)=(I+QD^(-1)Q†)/3, confirmed directly by the two identities. This is not an existence proof of small modes, but pinpoints that a retained uniform gap does not follow from the joint-domain lift.

## One Schur/one score and the signed denominator

The first lifted Pfaffian logarithmic mass mark is +(1/2)Tr G, an original support-rooted score. Once the retained Gaussian is integrated, the complementary mass mark is +(1/2)Tr(M^(-1) M′) on invertible fields. Here M′=3QG²Q†. The exact identity for the combined vacuum score is

    (1/2)Tr G + (1/2)Tr(M^(-1) M′) = (1/2)Tr D^(-1).

It follows either by differentiating the exact determinant factorization or by the Schur inverse identity; no target dependent constant is differentiated. At zeros the correct term is the derivative of the Pfaffian polynomial (ordered minors), not either apparent inverse separately. Thus the retained term can restore precisely the uncontrolled physical resolvent without affecting the pre-integration rooted score theorem. A local original mass mark replaces I by Π_x and has the exact full retained coefficient documented in [complete local mark](c14_complete_local_mark_pressure_variation.md); that one translation-invariant fully integrated scalar has additional transfer control, not a general retained/source estimate.

A usable next lemma would need weighted bounds for inherited retained low singular subspaces jointly with the original gauge weight and **source marks**, including their saturation at zeros and with the original signed denominator. Merely proving exponential decay of G, paying all formal supports once, or charging the pre-integration Schur and rooted score separately does not pay this. The #166 exact original Haar integration preserves original normalization and every mark, but exact Fubini does not bound their signed quotient; the #173 finite Ward tail delivers a pre-readout mass jet, not the lower-trace bound needed to apply it at the physical root. No remote modifications or new closure conclusion.
