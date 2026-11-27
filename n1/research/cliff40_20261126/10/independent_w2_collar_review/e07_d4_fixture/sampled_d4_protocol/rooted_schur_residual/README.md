# Slab-residual certificate for the retained Schur bilinear
Use actual AP rooted Schur slabs, real bare mass at certified half-margin, and exact port construction from rooted_schur_support. On slab s write A_s=D_EE and let T_s extract its two endpoint faces, duplicating the endpoint if L=1. Outer contractions J_in,s and J_out,s send retained vectors to faces and faces to retained output; their global (direct sum) maps are contractions by the native orthogonal gamma0 spin halves, with original AP wrap signs. Let Σ be the *positive algebraic correction* to subtract in S_D=D_II−Σ.

For arbitrary retained (possibly multicolumn) test x,y, approximate response ztilde_s to b_s=T_s† J_in,s x, true residual r_s=b_s−A_s ztilde_s, and output test port h_s=J_out,s† y, the bilinear error is exactly sum_s <h_s,T_s A_s^-1 r_s>_F (standard complex inner product). Given both Re A_s≥γ_s I and Re A_s≥T_s†T_s/4,
   ||T_s A_s^-1 r_s||_F≤(2/sqrt(γ_s))||r_s||_F.
Proof: put z=A_s^-1 r; then ||T_s z||_F²/4≤Re<z,r>≤||r||²/γ_s.
Thus
   |δ〈y,Σx〉| ≤Σ_s 2||h_s||||r_s||/sqrt(γ_s)
              ≤2||y||(Σ_s ||r_s||²/γ_s)^1/2.
The first sum is support-local: if y misses an endpoint port the error there is irrelevant. The second bound has no extraneous number-of-slabs factor, using Σ||h_s||²≤||y||². If certified local relative errors ||r_s||≤ε_s||b_s|| are used, global error ≤2 max_s(ε_s||T_s||/sqrt(γ_s))||x||||y||; the max, not their sum, follows from orthogonal input spin-half maps. All residuals must be unpreconditioned/native and certified; opaque local stopping tolerances are not such estimates.

If support allows, split actual residual r_s=T_s† q_s+g_s. Use previous face response control ||T_s A_s^-1 T_s†||≤4 and the previous interior inequality; the face error bound becomes 4||q_s||+2||g_s||/sqrt(γ_s), independent of γ for a pure face residual. For singleton T_s=(I,I) choose q=(r/2,r/2), g=0. This bound is optional; take the smaller of valid error bounds, and optionally intersect the bilinear result with prior absolute magnitude bound 4||x||||y||. For larger low-gap slabs face split can avoid needless inverse-gap loss; on the actual N6 singleton example the generic energy bound is slightly tighter. An optional dual correction could further tighten this, but may need a second response and was not evaluated.

## Real zero-solve N6 instance
Original U700050 normalized dyadic, mass −1/5184, archive/fields bound by SHA. Use source0 cached center X=original 12 raw column solution, x=y=X on retained I={0,2,3,4}, ztilde=−X on E={1,5}. Since RHS lies entirely in I, exact residual in each singleton exterior is simply (D X−B)_E,s. Existing directed binary64 AP reconstruction of normalized quaternion operator independently recomputes these residual arrays. Norms are aggregated with outward nonnegative sums and square roots. Actual h_s norm is available by taking P_plus y_left and P_minus y_right (gauge/AP links are unitary, preserve each face norm). In particular wrap slab5 ends at retained t0; its orientation is used for residual, its AP sign does not change port norm. Both caps are <2e−14 for generic absolute error. This is a raw Frobenius test using archived columns, not a physically normalized source operator or a signed conditional moment; no new solve, Pfaffian, field, chain or Git was performed.

Save per-slab layout/AP/same-field/mass hashes, both port identities, exact x/y order, approximate z byte digest, native b algorithm, backend/rounding, independent r slab norms (or q/g separately), positive γ_s verified premise and both aggregate/support-local margin. Reproduce with:
    python -B -W error check.py --native-dir PATH/untouched_upstream_53_sources \
      --field PATH/start-700050.npy --anchors PATH/anchors.npz \
      --midpoint PATH/midpoint_low_channel/receipt.json

