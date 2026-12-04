# The N36 one-seam angular channel cannot supply the original separated Ward rows

Use the frozen flat exterior and single temporal link \(U_0(35,\mathbf0)=q=(x,\sqrt{1-x^2}\,n)\) of [the ordered angular fixture](WARD_N36_AP_SEAM_ANGULAR_RESPONSE.md), retaining \(m=-1/2\) and the original AP closure. Gauge links and clovers are gauge-periodic; the antiperiodic minus sign is in fermion paths. The orientations below use \(P_{0i}=U_0U_iU_0^{-1}U_i^{-1}\), followed by the positive time-oriented clover average in [the original reflection note](../finite_interfaces/original_graded_clover_reflection.md). The fundamental color skew map is fixed here by \(\operatorname{skew}(q)=\sqrt{1-x^2}\,n\); a common alternate physical normalization scales every leaf by the same factor.

## Actual signed clover leaves and their time halves

Put \(v=\operatorname{skew}(q)\). Use the four oriented leaf words based at the same site, in chronological labeling \(A,B,C,D\):
\[
 (0,i,-0,-i),\quad(i,-0,-i,0),\quad(-0,-i,0,i),\quad(-i,0,i,-0).
\]
Here \(0,-0\) mean positive and negative temporal steps. \(A,D\) are future; \(B,C\) past. A word with exponent \(+\) or \(-\) for the unique nonidentity link has skew term \(+v\) or \(-v\); identity words have zero. Every path used to bring a leaf to its common base is a product of identity links and powers of \(q\), so the axis \(v\) is preserved **before** taking the signed sum. The exact table for each spatial plane is

| Base | Leaf \(A\) | Leaf \(B\) | Leaf \(C\) | Leaf \(D\) |
|---|---:|---:|---:|---:|
| \((35,-e_i)\) | \(-v\) | 0 | 0 | 0 |
| \((35,\mathbf0)\) | \(+v\) | 0 | 0 | \(-v\) |
| \((35,+e_i)\) | 0 | 0 | 0 | \(+v\) |
| \((0,-e_i)\) | 0 | \(-v\) | 0 | 0 |
| \((0,\mathbf0)\) | 0 | \(+v\) | \(-v\) | 0 |
| \((0,+e_i)\) | 0 | 0 | \(+v\) | 0 |

All other entries, in all four leaves separately, vanish, since they do not contain the active link. Hence the complete averaged electric curvature is
\[
 F_{0i}(t,\mathbf z)=\tfrac14v(\delta_{\mathbf z,e_i}-\delta_{\mathbf z,-e_i})
                                  (\delta_{t,35}+\delta_{t,0}).
\]
The origin cancels within the **same** temporal half; assigning a common half-weight to its two leaves does not change the cancellation. At \(35\) only the future insertion is supported, at \(0\) only the past; the native reflected sign exchanges halves and does not create a remote supported leaf. All magnetic curvature is zero. The odd fermion field at the clover base and its original spin matrices do not alter this gauge support. The AP sign of a fermionic seam crossing never multiplies the gauge plaquette words.

## Two exact obstructions, distinct from an equivariant marked comparison

1. **Temporal support.** The physical centered Ward clock set is \(h=11,12,13\) at \(N=36\). Both marked electric slots, including each half slot weighted as in the native two-step transfer, require a nonzero electric leaf at their base. The difference set of the only available time bases \(\{35,0\}\) is \(\{0,\pm1\}\) modulo 36. Thus the original electric–electric, electric–magnetic, magnetic–electric and magnetic–magnetic rows at all three clocks vanish **pointwise as undivided marked integrands** on the whole one-seam conditional field, for every \(q\), before the Haar integration, spin output sums or number of origin averages. Put differently, there is no marked pair to propagate regardless of the size of the AP selected coordinate propagator. The exact current identities \(T_0=\gamma_0\chi^E\) and \(S_0=\gamma_0(\chi^B-\chi^E)\) use the same support; shifted readers use exactly the adjacent clocks above. The original restricted Ward determinant scale is zero here. This cannot supply a quotient sign or positive Ward margin.

2. **Neutral contraction even when two bases are available.** Every surviving clover leaf has color parallel to \(n\). An arbitrary gauge link path on this field has adjoint transport \(R(q)^k\) and hence fixes \(n\) exactly; conjugating to another gauge just transports all the factors covariantly. Clifford matrices and time half-weights act on spin/time, not color. Thus any two complete physical clover pins from this field contract the charged tensor by the two neutral projectors. In the tensor notation of the angular fixture,
\[
 n^\mathsf T(I-nn^\mathsf T)n=0,\qquad n^\mathsf T L_n n=0 .
\]
So **both** center-even retained angular effects in that coordinate response disappear from a native clover pair, not through an isotropic average but by exact neutral contraction on every \(q\). The statement is valid for arbitrary spin/spatial endpoints: the Wilson operator restricted to color \(n\) is exactly the flat AP Wilson operator because its only varying adjoint link fixes that color. The restricted raw signed cofactor can still carry the common vacuum factor \(V(q)\) and actual \(v^2\) from two supported leaves; neither generates the deleted angular effect. At \(v=0\) all leaves vanish outright. The independently inserted traceless adjoint matrix in the prior coordinate-pin comparison is not a native gluino–glue clover leg and must not be substituted for it.

The existing one-seam construction therefore cannot produce nonzero genuine separated Ward data by refining quadrature, adding more coordinate pins at the old times, or rotating a common gauge frame. To test all three clocks with only temporal active links, e.g. a second active step \(11\to12\) would supply the missing time window \(\{11,12\}\) alongside \(\{35,0\}\); distinct transported color directions are also needed to remove the neutral-channel obstruction. These are **necessary design changes for that route**, not measured positive endpoints or a guarantee that the full leaf sum is nonzero on the new field. No unrestricted conclusion or score.

The exact replay enumerates 54,000 based oriented leaves in a spatial neighborhood covering all possible incidence, plus all 108 shifted-time origin checks; it separately tests 12,288 neutral color/transport identities on integer quaternion-axis fixtures. Outside the incidence neighborhood no plaquette word can contain the active link, and purely spatial words cannot contain a temporal hop anywhere. The replay tests the literal link paths instead of a linearized orientation surrogate.
