# Ward: critical softness survives fixed supported nonresonant native defects

Keep the canonical 4D AP lattice, actual half-normalized \(D\), and its comparison \(D_0\) at a flat commuting toron in one common gauge. Set \(B=\gamma_5D\), \(B_0=\gamma_5D_0\), \(R^\pm=(B\mp i\eta)^{-1}\), \(T=\eta(R^+-R^-)/(2i)\), \(E=T^2\); let \(\eta=c/N\) for fixed \(c>0\). All endpoints are native collar admitted, and there is no altered Pfaffian law or a claim about a typical gauge chart.

**Distributed link refinement.** For the local link discrepancies \(\delta_e\) and \(\epsilon=\sup_e\delta_e\), the exact gapped Wilson sign-resolvent difference gives
\[
\|\Delta(y,z)\|\le C\sum_e\delta_e\,e^{-a[d(y,e)+d(z,e)]},\quad \Delta=B-B_0,\qquad \|\Delta\|\le C\epsilon .
\]
Indeed the Wilson kernel difference decomposes into link endpoint blocks; put one gapped weighted endpoint resolvent on each side of these blocks and integrate their product in the sign formula. The prescribed AP shift is present in both operators. The flat \(R_0^\pm\) and \(R_0^\pm T_0\) columns have bound \(C(1+d)^{-3}\) from the earlier momentum decomposition. Exponential convolution with these columns shows, for either \(u=P_x\) or \(u=T_0P_x\), that the row magnitude of \(R_0^\pm\Delta R_0^\pm u\) is at most
\[
C\sum_e\frac{\delta_e}{(1+d(y,e))^3(1+d(e,x))^3}.
\]
Use the exact expansion \(R^\pm-R_0^\pm=-R_0^\pm\Delta R_0^\pm+R^\pm\Delta R_0^\pm\Delta R_0^\pm\), \(\eta\|R^\pm\|\le1\), and \(E-E_0=T(T-T_0)+(T-T_0)T_0\). Taking column Hilbert–Schmidt norms gives \(C(\eta+\epsilon)\) times the \(\ell^2_y\) norm of the displayed nonnegative row majorant. In four dimensions convolution of two \((1+d)^{-3}\) kernels is at most \(C(1+d)^{-2}\), uniformly on tori (split into the two balls of radius \(d/2\) and concentric shells on their complement). Consequently the uniform discrepancy result has the sharper logarithm:
\[
\|(E-E_0)P_x\|_{\rm HS}\le C\epsilon(\eta+\epsilon)\sqrt{1+\log N}.
\]
It preserves the \(O(N^{-4})\) squared leverage at \(\epsilon\lesssim N^{-1}(1+\log N)^{-1/2}\); the uncollapsed majorant can be better for sparse or distant defects.

**Fixed support: no \(N^{-1}\) strength requirement if nonresonant.** Suppose all changed links belong to at most \(s\) sites/edges \(S\), with \(s\) cutoff-independent. Use \(W=e^{-a' d(\cdot,S)}\) for sufficiently small fixed \(a'\). The endpoint estimate factors \(\Delta=W K W\) with \(\|K\|\le C_s\epsilon\) by Schur, and \(W\) has bounded squared Hilbert–Schmidt norm (summing sites). Assume the pointwise Birman–Schwinger inverses \(I+K W R_0^\pm W\) have bounded norm uniformly in \(N\). This hypothesis holds for all sufficiently small cutoff-independent \(\epsilon\), because \(\|R_0^\pm W\|\le\|R_0^\pm W\|_{\rm HS}\le C_s\) by the native flat AP column bound, including at exact toron zero. The Woodbury identity then gives \(\|R^\pm W\|\le C_s\):
\[
R^\pm W=R_0^\pm W(I+K W R_0^\pm W)^{-1}.
\]
This formula is an exact identity even though the sign perturbation \(WKW\) is not literally finite rank.

Crucially the two resolvent signs should be combined before estimating:
\[
T-T_0=-T\Delta R_0^+-R^-\Delta T_0,\quad
E-E_0=-E\Delta R_0^+-T R^-\Delta T_0-T\Delta R_0^+T_0-R^-\Delta E_0 .
\]
Here \(W T_0 P_x\) and \(W R_0^+ T_0 P_x\) have HS norm \(O_s(\eta^2)\): by Fourier their pointwise bounds use, respectively, \(\eta^2 V^{-1}\sum_p(h(p)+\eta^2)^{-1}\) and \(\eta^2 V^{-1}\sum_p(h(p)+\eta^2)^{-3/2}\), each \(O(\eta^2)\) in dimension four at \(\eta=c/N\). The power counting is uniform in flat toron shifts by summing dyadic momentum shells of radius at least \(1/N\), with finitely many smaller modes, also exact zeros. Also \(\|E_0 P_x\|_{\rm HS}=O(\eta^2)\) since \(V^{-1}\sum_p \eta^8(h(p)+\eta^2)^{-4}=O(N^{-4})\). The same column estimates with \(P_x\) replaced by \(W\) follow via the bounded squared sum of the weights. Apply the second identity first to \(W\), grouping its first term with \(E W\) to obtain \(EW(I+K W R_0^+ W)\) on the left. All other terms have Hilbert–Schmidt norm at most \(C_s\eta^2\), using \(0\le T\le I\), the weighted flat estimates and the exact \(R^- W\) estimate. Thus \(\|EW\|_{\rm HS}\le C_s\eta^2\). Now apply to \(P_x\): the first term costs at most \(\|E W\|_{\rm HS}\|K\|\|W R_0^+P_x\|\), uniformly \(O_s(\eta^2)\). The rest again obey the weighted estimates, proving
\[
\sup_x\|E P_x\|_{\rm HS}\le C_s\eta^2.
\]
The earlier crude estimates used a global \(1/\eta\) inverse for the localized scatter, losing this stability to fixed-strength defects. The Birman–Schwinger hypothesis cannot be inferred for arbitrary admitted finite defects. Localized exact zero modes at an admitted embedded nonzero-index defect contradict the resulting leverage bound and force the inverse hypothesis to fail there.

On the same bounded four-angle flat toron chart about charged AP resonance use the eight-dimensional span of charged flat soft Fourier columns. Its pointwise amplitude norm is \(O(N^{-2})\) per normalized vector because there are only eight uniformly delocalized modes. Hence \(\|W v\|\le C_s N^{-2}\|v\|\) there, and \(\|Bv\|\le C\eta \|v\|+C_s N^{-2}\|v\|\) by the factorization. Min–max gives at least eight complex \(D\) singular values \(O(\eta)\), so at least four physical skew singular pairs of \(D_m\), \(|m|\le\eta\), also obey this upper bound. Without lower bounding or replacing the actual hard Pfaffian product \(P_4(D_m)\), the exact cofactor products obey \(P_{r+1}(D_m)\le C\eta^{3-r}P_4(D_m)\) for \(r\le3\). With the weighted local chiral square-root bounds \(\sqrt{\ell_\sigma}=O_s(\eta^2)\), the actual absolute Ward double-soft envelope is consequently \(O_s(\eta^{7-r}P_4(D_m))\) times the unchanged mark norm there. This is a deterministic subfamily with finitely supported nonresonant defects and no shown probability at physical coupling, not a bound on the ambient signed Ward numerator, denominator, or score gate.


**Quantitative topological alternative.** On the earlier fixed embedded nonzero-index defect, the previous localized-zero-mode proof gives a unit `ψ` with `Bψ=0` and `||Wψ||≥c_S`, because a fixed-radius neighborhood of the defect captures its norm. Then `||R^±W||≥||W(R^±)^*ψ||=||Wψ||/η`. Since `||R_0^±W||≤C_S`, the Birman–Schwinger inverse has norm at least `c_S/η`. Its reverse bound follows from `(I+KWR_0^±W)^{-1}=I-KWR^±W` and `||R^±||≤1/η`. Hence on this literal finite defect the norm is of order `η^{-1}`, not merely unbounded. This does not assert a probability or distinguish the signed original source saturation.