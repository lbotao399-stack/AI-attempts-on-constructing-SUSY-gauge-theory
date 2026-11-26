# Exact same-bond two-direction SU(2) log-jet projections

Extension of [the one-direction score projections](hit_score_projection_footprints.md) for the original [#156 Eqs. (22)–(24), lines 415–459](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/99659dfc3f2bd752fd64dc763bc05c4aa2155a59/n1/research/cliff40_20261126/10/README.md#L415-L459). It identifies the exact scalar projection channels whose fine read sets need proving. No actual fine-link prediction ledger or W5 price is asserted.

Fix \(b,V_b\) and two coarse directional matrices \(A,B\in\mathfrak{su}(2)\) on \(b\), marked in prescribed order \(V_b(z,w)=e^{wB}e^{zA}V_b\). Put \(H=V_b Q_b(U,t)^{-1}\), where \(t\) is the actual original tag, and use \(P_X=\tfrac12\operatorname{tr}(XH)\). Let
\[
 d=-\tfrac12\operatorname{tr}(BA),\qquad C=[B,A]/2 .
\]
Then \(BA=-dI+C\), and \(AB=-dI-C\). For \(X=A,B\), put \(c_X(v)=\cos(\|X\|_{\rm op}v)\), \(s_X(v)=\sin(\|X\|_{\rm op}v)/\|X\|_{\rm op}\) with the continuous zero-matrix convention. Multiplying the two matrix exponentials in the original order gives the exact origin-zero holomorphic log ratio:
\[
 \frac{\log R_b(z,w)}{\beta\,\mathrm{penalty}}
 = (c_B(w)c_A(z)-1-ds_B(w)s_A(z))P_I
 +c_B(w)s_A(z)P_A+s_B(w)c_A(z)P_B+s_B(w)s_A(z)P_C .
\]
Consequently the mixed logarithmic derivative is \(\beta\,\mathrm{penalty}(-dP_I+P_C)\). Reversing the order switches the sign of \(P_C\), not the scalar term. In particular the half-sum of the two ordered contact derivatives only sees \(-dP_I\), and their half-difference only \(P_C\); symmetrizing the ordered derivative loses information. The ratio itself has the additional mixed product \(S_A S_B\), and the denominator and connected response must still be retained. If the two marks instead have disjoint coarse-bond support, this same-bond logarithmic contact is absent by Eq. (24); no conclusion about the product or connected response follows.

## Minimal projected read tests (fixed original marks and direction matrices)

- **One isolated ordered mixed log contact:** exactly one scalar suffices, \(P_{BA}=-dP_I+P_C\). If \(A,B\) are perpendicular under \(-\frac12\operatorname{tr}(AB)\), it is only \(P_C\). If parallel and nonzero, it is only \(P_I\) times the known scalar. If either is zero, it is identically zero.
- **Both cross-order contacts:** each of \(-dP_I\) and \(P_C\) must be preserved when they are nontrivial. If \(d=0\), only the commutator projection is needed; if \(C=0\), only the scalar part is needed. Testing first scores alone does not test either contact.
- **Entire ordered two-parameter multiplier:** if \(A,B\) are linearly independent, equality on an auxiliary neighborhood is equivalent to equality of \(P_I,P_A,P_B,P_C\). The first pure derivatives give \(P_A,P_B\); any nonzero pure second gives \(P_I\); then the mixed derivative gives \(P_C\). These matrices span the real quaternion representation (the commutator is nonzero and perpendicular to their plane), so this is equivalently equality of the full compact prediction factor \(H\) at fixed \(V_b\). It does not give a reduced original prediction footprint for generic noncommuting directions. For collinear directions not both zero there are only two required linear projection channels, \(P_I\) and one nonzero generator projection. Both zero, or a vanishing prefactor, gives no projection requirement. This is a criterion for required projections, not a claim about number of globally independent real coordinates on SU(2).

For an outside fine read, the new \(P_C\) can vary even when both first-score projections and \(P_I\) are invariant, so it can introduce an additional fine-read footprint. It is a third traceless projection (and fourth channel including \(P_I\)), not another independently assumed tag. No removal of an original label read is authorized solely by this elementary multiplier test: use the full fixed-label coefficient/eligibility/Schur/restoration ledger and unchanged base normalization.

## Exact unit-quaternion replay

Take \(A=\mathbf i,\ B=\mathbf j\), \(H_\pm=3/5\pm(4/5)\mathbf k\). Then \(P_I=3/5,\ P_A=P_B=0\) at both fields, but \(P_{BA}\) is respectively \(+4/5\) and \(-4/5\); reversing marks reverses each sign. The replay additionally verifies nonorthogonal \(B=(3/5)\mathbf i+(4/5)\mathbf j\) with exact contacts \(7/25,-1\), and parallel \(B=-2A\) with no commutator. These are exact SU(2) arithmetic witnesses, not evidence about which fine links actually realize these changes for the pinned tagged prediction. Run `python3 hit_two_score_projection.py`.
