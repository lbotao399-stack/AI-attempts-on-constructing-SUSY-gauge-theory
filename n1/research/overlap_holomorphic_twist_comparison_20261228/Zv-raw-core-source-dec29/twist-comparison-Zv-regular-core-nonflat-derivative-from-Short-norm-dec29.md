# Regular-core nonflat gauge-tangent derivative estimate from the original Short norms

This pays the previously proposed **regular argument / finite interior core** derivative condition for the auxiliary raw spin-bilinear source, using the literal normalized derivative norms already in the original schedule. It does not pay forced-entry/mask derivatives or the physical current/complete local breaking matching.

Pins: Short 405ee400d23b32b4ea4bdf69bd671c8a1e94a5e2 §§4–6, Lemma2 (16)–(22), Lemma4,5; Fixed marks 8f15ec7cbb92f9f578b34d0b69d17cec24aed34b §§1,2,4; Fixed integration b02b1eb09ca4622023ba5ec0ac1bf3cbfb7130e9 §5; Columns 0af3494e8e99bbc22130965f8848da43fbe0af50. Use the original finite fixed dimension/slot roster and deep interior q±K window, common h, L, x_s/x_q→1, t_s/t_q→1. The actual weak norm on regular links uses logarithmic variation scale t_s. **Fixed marks §1** explicitly includes the regular link derivatives (through the prescribed order) in the array norm and only a VALUE norm on forced entries; this distinction is essential.

## 1. Auxiliary source array derivative within the regular norm

Construct the auxiliary regular-start Z_v field of Short (7), w4, two opposite-chiral spin slots, one covariant difference. Its flat Wick polynomial has only two spinor slots; no curl, and no one-letter invariant. Write the integrated array A_s=CP_s+R_s as in Short §4. At t=q+2K, original (17) gives |P_t|_κ≤P_q^C L^{CK}, |R_t|≤P_q^C L^{CK} t_q. On this single-label input Lemma2 has just one partition, so its exact error majorant is
 
   |R_s|_1 +|r_s| ≤ P_q^C( |R_{s+1}|_1 + t_q |P_{s+1}|_{κ,1} ).
 
With (21), iteration over at most 3K levels yields |R_s|_1≤P_q^{CK} L^{CK} t_q, after enlarging fixed C. This is exactly the bound used in original Lemma4/§6; importantly these total norms in (17),(22) are the original normalized regular derivative norms, not only numerical expectations.

The flat step (18) never creates gauge slots from this pure spin Wick polynomial: spin open maps and contractions are independent of dy, contractions only lower two slots to a constant (omitted). Thus each P_s is still pure spin, degree two, with |P_s|_{κ,1}≤P_q^{CK} L^{CK}. For its covariantization CP_s, the only regular link dependence of this polynomial is the restoration of paths/root frames; original Fixed marks §4, Directions, says a positive normalized derivative of each such path or difference of restored end/frame paths, through fixed R, costs C_L(1+b)^C t_s (or t_s+t_{s+1}), with fixed finite slot count. Moment costs of the extra positions are paid by the spare three quarters of the weight in Short (20). Hence on regular arguments the first **normalized** link derivative of A_s obeys
 
   || ∇_{t_s} A_s ||_{regular,1} ≤ P_q^{CK} L^{CK} t_q .
 
Here ∇_{t_s} is the link derivative paired with a normalized weak direction; explicit normalization factors from fixed spin slots are those already in the original source norm. The nonflat remainder supplies the O(t_q) even if it contains a normalized curvature slot; raw/source spin-only part supplies the O(t_q) from the path derivatives. This corrects the earlier tentative worry about an inverse t from a regular higher-slot tail: on this auxiliary core the actual remainder is small in the required derivative norm, not merely in its numerical coefficient. It does not address arbitrary native source arrays outside this regular-start comparison.

## 2. Apply exact nonflat tangent discrepancy

Use the exact two-endpoint identity
   v_e−p_e=(1−Ad U_e)(η_mu/2−ω_x)
for constant external polarized velocity η and local ω=−η·(x−root), before the common physical explicit g. On regular rooted arguments the logarithm in the weak bound gives this difference of size t_s times the required polynomial position weight. Thus its pairing with the regular normalized link derivative uses a bounded direction in ∇_{t_s}, with no 1/t in that pairing, and is at most
 
   P_q^{CK} L^{CK} t_q = o(1).
 
The last step uses the actual Short Lemma4 logarithm budget C(1+loglog x_q)^9 versus −(1/2)log x_q for t_q. Restoring the original explicit g factor gives o(g) for this regular-core **nonflat discrepancy** contribution, under the same normalization of the microscopic two-endpoint velocity and the actual fixed three-open-spin recipient. The pure-gauge part is evaluated by the exact invariant polynomial moment identity, so does not need the above estimate and includes the regular frame/path derivative at flat zero momentum. This is a controlled component of the actual marked calculation, not a bound of arbitrary weak tangent of a source with curvature slots.

For comparison with restored native G_s, Lemma5 (26),(27) controls A_s−G_s in original normalized norms at interior distances from the start. The remainder paired with the discrepancy has an ordinary norm bound (no division by t), because the tangent itself is O(t_s) before ∇ conversion; at the fixed interior q it is o(1). On the actual summed outer profile or full ordered transport the standard marked tail must still be paid, not inferred from a fixed q estimate. Near the terminal start the auxiliary field bounds above apply to A_s itself.

## 3. Remaining scope

The gauge tangent can hit a mask, rank fallback, cutoff or source-coefficient realization on **forced** entries where the original norm is VALUE only. A derivative estimate there cannot be inferred from (22). Exact covariance may cancel pure gauge variation of an invariant indicator, but nonflat discrepancy on such a boundary requires separate actual integration/exceptional control with the original support ledger and a correct treatment of sharp indicators (restore original terms rather than differentiating a discontinuous auxiliary flag). Also variable/hard spin velocity can pair with additional slots; the three-open-spin core calculation does not pay all such hard-contact histories. The original current action q in Symmetry is a flux on continuum physical fields, not the finite raw link variation. The E08 complete-breaking local terms and original E12 contact source equality must still be inserted and justified in this exact low source gauge; no generic finite counterterm excluded. Thus regular-core source derivative is now grounded in existing primary estimates, not the full ζ/g physical theorem. No higher Q or NP coefficient claim or score.
