# Exact cancellation of interior columns after physical conditional integration

Human operator: Guo Shaoyang. Derivation: ChatGPT, GPT-6 Astra Pro,
`/root`; independent derivation check and this write-up:
`/root/endpoint_route`. Internal same-system AI work. This is a new
source-inclusive conditional cancellation on the actual positive-mass
Wilson–Majorana law, not a claim of an endpoint sign.

## 1. Full physical one-block law and source

Keep the original domain `3|N`, `N>=36`, `t=N/3`,
`beta=4 log N`, `0<m<=1/2592`. Let E be all original links whose
endpoints lie in the five temporal slices `t-2,...,t+2`, including
all spatial links on these slices and all four intervening temporal
layers. Thus `n_E=19 N^3`. Every link incident on any site in the
three interior slices `t-1,t,t+1` is variable. All other links are
fixed during this conditional integral and integrated afterwards.
The slab F around time zero is defined periodically in exactly the
same way, including the original fermionic seam.

Fix the same physical exterior and reference links as in the
source-sewing theorem. Write

`D_E=D_0+V_E`, `R_E=D_E^(-1)`.

The normalized measure nu_E is the original Wilson factor, including
all plaquettes meeting both E and the fixed exterior, times the
original oriented positive Pfaffian of the **full four-dimensional**
D_E. It is integrated over every E link. The other block is frozen
at its reference links in this single-block law. No pure-gauge law,
absolute Pfaffian, conditional current denominator or deleted
fermion hopping is substituted.

Let h_X be the complete four-output rectangular row of one original
linear gauge-invariant fermionic source X: the complete chi on slice
t, or the complete centered derivatives of S_0 and T_0. Their clover
supports are all contained in E. Their fermion supports lie in the
three interior slices. All input spinor and color coordinates,
spatial sums and original relative signs remain in h_X. The full
spinor source is `X=h_X lambda`, and h_X is extended by zero off E.

## 2. The integrated full cofactor row is zero on interior columns

Define the full-lattice row

`B_X=E_(nu_E)[h_X R_E]`. (1)

The original C^(-1) factor in a Gaussian cofactor can be restored on
the right; it is a fixed local unitary commuting with color rotations
and does not change any vanishing assertion below.

Choose any interior site b and any SU(2) element g. A local gauge
transformation at b changes only variable E links. Its action leaves
all fixed exterior links unchanged and preserves the complete Wilson
factor, the full positive Pfaffian and Haar measure. Let G_b act by
Ad(g) on the three colors at b and trivially elsewhere, retaining all
four spinors. Exact source and Wilson covariance give

`h_X(U^g)=h_X(U) G_b^(-1)`,

`R_E(U^g)=G_b R_E(U) G_b^(-1)`.

Thus **the entire source-bearing row**, not either factor separately,
transforms as

`h_X(U^g) R_E(U^g)=h_X(U) R_E(U) G_b^(-1)`. (2)

Changing variables in (1), then applying the full adjoint Haar mean
`int dg Ad(g)=0`, proves

`B_X P_b=0` for every interior site b. (3)

Here P_b retains all twelve original site-spin-color columns. This is
an exact zero after physical conditional integration, uniform in the
fixed exterior and positive mass. It is not a statement that h_X or
R_E is independent of anything, and no product of separate charged
means is used. In cofactor language, the complete source is gauge
invariant and its sole remaining open fermion color at b is charged;
that charged open row has zero conditional expectation.

## 3. The averaged dressed source has no center-slice columns

Let P_E project onto all site coordinates in the slab and let

`L_E=(I_E+(P_E D_0^(-1) P_E) V_E)^(-1)`

be exactly the left dressing from the source-sewing theorem. Both
D_0 and D_E are original positive-mass Wilson matrices; the dressing
is an identity between their full resolvents. The inverse identity

`L_E=I_E-(P_E R_E P_E) V_E`

and `h_X=h_X P_E` imply, with zero extension off E,

`h_X L_E=h_X R_E D_0`. (4)

Indeed `R_E D_0=I-R_E V_E`; its product with h_X has no columns
outside E. Since D_0 is fixed during the conditional integration,

`f_X:=E_(nu_E)[h_X L_E]=B_X D_0`. (5)

The original Wilson matrix is nearest-neighbor in all four directions.
For a site c on the center slice t, all sites b for which
`P_b D_0 P_c` is nonzero belong to the interior slices
`t-1,t,t+1`. Equation (3), applied to every one of those complete
site blocks, gives

`f_X P_(slice t)=0`. (6)

The row f_X is supported on the four remaining slab layers
`t-2,t-1,t+1,t+2`. Boundary layers are **not** set to zero. They
retain the complete source dependence on the exterior through which
the current must propagate. The derivation applies equally to chi,
partial S_0 and partial T_0, including their full four spinors and
spatial sums.

The right source dressing has the symmetric statement. If k_Y is the
complete right source column, including its original charge-
conjugation convention, write `D_F=D_0+V_F` and
`mathcal R_F=D_F^(-1)` for the full one-block inverse, and put
`A_Y=E_(nu_F)[mathcal R_F k_Y]`. This inverse is distinct from the
right dressing `R_F^dress=(I_F+V_F(P_F D_0^(-1) P_F))^(-1)`.
The full open rows of A_Y vanish on the interior sites of F by the
left-color version of (2). The exact right-dressing identity gives

`g_Y=E_(nu_F)[R_F^dress k_Y]=D_0 A_Y`,
`P_(slice 0) g_Y=0`. (7)

Periodic slab coordinates around zero and the original antiperiodic
seam are retained; color gauge transformations commute with the seam
sign. No artificial temporal boundary condition is introduced.

## 4. Consequence for the full signed anchor

The reference-product single-crossing anchor at fixed exterior is
exactly `f_X (D_0^(-1))_EF g_Y`, with the original spinor readout.
Equations (6)–(7) remove its center-slice columns and rows exactly,
without a norm estimate and without dropping any source term. The
boundary-to-boundary contraction and the physical exterior marginal
remain. The source-sewing error, its conditional density correction,
and the two independent histories of the original numerator remain
as stated in the companion theorem.

This cancellation is compatible with the correlation-one orbit
result: a **fully contracted** color singlet is retained by orbit
averaging, whereas (1) has an unpaired interior adjoint color. No
claim that a physical contracted current vanishes is made. The
boundary contraction still has no proved sign, and (6)–(7) alone do
not make the signed anchor exceed its explicit error or certify a
same-mass determinant margin.

The original cubic force/source term is preserved through the
inherited full Ward identity used to write the numerator in terms
of s_i and tau_i. It is not independently discarded during this
linear-source calculation.

## 5. Evidence and novelty boundary

The exact Haar first moments in `verify_orbit_covariance.py` verify
the finite representation projector used in (3); its complete spinor
construction retains all four outputs. The resolvent identities (4)
and the one-crossing algebra are the existing joined exact check of
the source-sewing theorem. No new independent finite group is claimed
for reusing these identities. The actual-law gauge invariance,
conditional variable-star support and nearest-neighbor inference
(3)–(7) are analytic statements with the proof above.

The source normalizations and clovers are pinned to PR #223
`c9db87beb60f435f279905616445aeb4fd897132`, original
`b08_ordered_current_20261129/physical/inputs/current_and_ward.md`;
the readouts and full Ward relation are pinned to PR #247
`6cdea086509eac8902e4d9802f6fa7638901c949`,
`inputs/original_condition.md`. The earlier #221/#223 conditional
centering concerns bare charged coefficients or full connected
pairings. Equations (3)–(7) instead condition the complete physical
cofactor-bearing open source and prove the exact surviving support
of its dressed mean. No scored gate, owner or regulator is changed.
