# C14/E07 native t2: complete p-active Wilson moment block

Frozen same-law scope: original N=6 AP beta8 m=0 t2 exterior, original marked q hard-repair signed density, original D4×B0 Pfaffian cofactor, no truncation in any of the nine integrated link domains. Compute only the longitudinal pair (M_{p,0},M_{p,1}), where (p=U_3(2,0,0,0)) and (M_{p,j}=int p_j Q) with the relative-B convention used by the q block. Two other p coordinates vanish by the pre-existing exact common axis2/color-e1/spin reflection. It changes neither AP time ordering nor individual p site/direction and flips the transverse color coordinates. No transverse numerical estimators.

## Frozen shared cubature
* Native p h48 exact-polynomial degree 6 Radau×Lebedev (positive 79 nodes, radial residual <4.57e-39 before rounded support). Original source can acquire a linear factor in p, so the previous 36-node rule cannot be used for these integrals. This rule was independently tested against the larger 128-node native source control at fixed q and B=I.
* Native r h48 exact-polynomial degree 5 old36 is still authorized: no new factor of r is inserted.
* Native unweighted even q order-4 signed rule uses 65 physical occurrences: 8 nonpole points x 8 angular phases + 1 pole. The q Pfaffian cofactor remains antipodal even because q is not used directly in D4/B0; multiplying by p leaves this property. There are 184,860 total native p/q/r integrand occurrences, in two disjoint q-index strips, not 184,860 stochastic draws.
* In each actual native p/q/r source solve propagate both p scalar and p color1 weights to the whole common 72-image first-B response, with identical pre-existing true-positive-B compact cubature tail envelopes for second and higher orders and the matching real normalized B anchor; no independence asserted. Since the new p support extends to ||E_p||<1.132, the per-record native projected residual, raw/Pf caps, and rank Taylor cap are tested anew. Prior .1.04 bound for the *B* compact angular support does not bound p.

## Ordered p derivative
Exactly 6 original unmarked p-active plaquettes, no overlap with the three marked q chart letters, and 18 distinct external physical spectators. Differentiate each literal ordered product at frozen t2, multiplying each Wilson derivative by 8 under d/dtheta exp(theta e_j)U. At p=(1,1,1,1)/2, all 54 exact-rational two-sided Cayley checks differ from this tangent by at most 4.080e-12 at parameter 1e-6. Apply resulting exact 3x4 matrices to the common p moment vector and optimize the joint bound across its four interval corners, with conservative rational norms. This controls `sum_e h_e . M_p(e)` for any vector of unit-bounded tangents simultaneously, not 18 separate laws or a net determination of signs. The single positive matching Z_B normalization is applied once.

This controls only the fixed-Q derivative of the six p-active unmarked Wilson factors. It does not differentiate Pf/Q, inactive W_*, or the original uncut denominator. In particular no global-D4 or rubric inference. No uploads.

A stronger exact simplification holds at this t2 exterior: all 18 coefficient matrices annihilate the scalar column, and every color1 column has Euclidean norm exactly 8. With transverse moments zero, the sharp directional supremum for any fixed true M is exactly (144 |M_{p,1}|); the reported bound never pays for the much larger scalar moment. Rational sums of squares independently check these identities for all paths, including four colored tilted columns. In the per-row arithmetic envelope for color1, also use E|p1| ≤ sqrt((1−E[p0²])/3) < .143, verified from the exact fractional rule moments rather than pretending all coordinates have unit mean.

## Completed directed result

Both CPU strips passed under warnings-as-errors, 91,008 + 93,852 = 184,860 true records (longer numerical kernel strip 144.2 s, plus source authentication). Common relative-B intervals:

| Moment | Numerical center | Directed outer interval |
|---|---:|---:|
| M_p0 | -8.19214459102148e-14 | [-1.31232822205607e-13, -3.26100696148230e-14] |
| M_p1 | -7.08140756667324e-20 | [-6.60100536263776e-15, +6.60086373448643e-15] |

The small negative center of p1 is not a sign result: its largest uncertainty is q TV times the source replay allowance (6.048e-15). The scalar p0 is strictly negative, but does not contribute to this derivative. The sharp directional norm applied to the p1 interval gives **strict absolute-bare p-group cap 9.11416e-13**. Verified p/q 18-spectator rosters are disjoint. For all 11 p+q Wilson factors the legitimate common original-bare cap is **strictly below 1.69272e-12**, not full-exterior. Machine common 36-slot followup manifest has 4 computed, 18 exact zero, 14 missing. Prior q-only manifest left unchanged.

Replay with single-thread Python -u -W error: e07_pgroup_common.py /tmp/susy-near-zero-archive.FvCEaK 2 0 4 and disjoint 2 4 9; regenerate ordered path coefficients with e07_pgroup_ordered_coeff.py, then e07_pgroup_common_gate.py. Gate pins hashes for native signed rule, degree6 p rule, coupled B reference, and derivative path coefficient JSON. Receipts: e07_pgroup_common_2_{0,4}.{txt,npz}, e07_pgroup_common_gate.txt, e07_pgroup_result.json, e07_wilson_common_36_t2_pq_manifest.json.
