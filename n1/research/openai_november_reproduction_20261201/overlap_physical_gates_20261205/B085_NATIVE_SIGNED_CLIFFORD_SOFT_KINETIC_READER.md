# B08.5: actual signed gauge-dressed Clifford soft kinetic reader
December 5, 2026. Original native AP overlap and actual normalized Wilson gauge weight with the adjoint-overlap Majorana Pfaffian. This consumes the high-probability local Chern soft-band theorem in B085_PHYSICAL_PROBABILITY_LOCAL_TWIST_CHERN_SOFT_BAND.md and uses no inverse-conditioning assumption. It IS a linear signed noncontact Clifford spectral response, but not yet the actual Ward χ reader, a local 1PI wave residue, or a score closure.

## Exact fieldwise polar sign identity and noncontact meaning
Let W=V H with H=|W|, δ I≤H≤Λ I on the admitted actual fields, D=(I+V)/2, and S=D^-1−I on actual nonsingular fields. Set C_W=(W−W†)/2. With the original covariant forward shifts T_μ (including AP seam),
 C_W=½ Σ_μ γ_μ(T_μ−T_μ†)
up to the native overall Dirac orientation already fixed by W; it has NO onsite block and is precisely the original gauge-dressed nearest-neighbor Clifford reader. For f≥0 a real function of D†D put
 N_f=Tr[(I−D†D) f(D†D)],
 K_f=Re Tr[C_W f(D†D) S].
Each term of K_f is a truly gauge-invariant linear two-point trace C_W(x,y)[f S](y,x), with original adjacent-site adjoint transporter and fixed γ_μ sign, never a squared norm or a source chosen by the phase of S. Summing spin/color and both original orientations gives the real response. It is an explicit diagnostic of the original two-point pairing with the filtered source, separate from the physical Ward current χ.

To prove the sign, diagonalize the actual normal V in its original finite-dimensional fermion Hilbert space. If Vφ=e^(iα)φ, D†D eigenvalue is σ²=(1+cosα)/2 and S eigenvalue is −i tan(α/2) (nonzero physical Pf field). Although H need not commute with V, the diagonal exact matrix element is
 ⟨φ,C_W φ⟩=i sinα ⟨φ,Hφ⟩.
Consequently
 K_f=2Tr[H (I−D†D) f(D†D)],
 2δ N_f≤K_f≤2Λ N_f.
This is a pointwise bounded signed cancellation of the original inverse poles within the native linear reader; it is not a bound on the divided inverse itself. It handles arbitrarily ill-conditioned actual nonsingular gauge fields. Original p_D gives zero probability to singular fields; define the observable as zero there in the normalized p_D law, with no claim about additional raw multi-source residues on those fields. The positive bounded trace also provides an unmistakably integrable version. Compare with the nominal overlap's own anti-Hermitian kinetic pairing: ReTr[(D−D†)fS/2]=N_f exactly. Thus the local native Clifford direction measures the same positive spectral strength up to the displayed constants, on the same exact gauge histories, with no auxiliary signed gauge determinant.

## Actual physical ambient and conditional amplitude
Use f=1_(0<σ≤μ), μ=L/N, with L from the already proved local Chern estimate. On the actual high-probability event I(U)=±3, at least one genuine original AP σ lies in this interval on original nonsingular fields. Consequently N_f≥1−μ² there, so E_phys K_f≥c[1−exp(−c'N⁴logβ)], at the unchanged β and normalized physical Pf. The expectation of the spatially/temporally averaged density is ≥c/N⁴; all original directions are summed, and no individual temporal component sign is asserted. In fact for ANY original gauge-measurable conditioning (e.g. genuine coarse gauge fiber), the two fieldwise bounds survive conditional integration and the ratio E[K_f|F]/E[N_f|F] is between the same positive constants on any support where its denominator is nonzero. No uniform probability of a particular coarse fiber is claimed.

The soft upper kinetic factor sharpens to 2/(1−2μ²). Indeed Re W=−I+Σ(1−(T_μ+T_μ†)/2)≽−I, while in a soft polar eigenvector its expectation is (−1+2σ²)⟨H⟩. Hence ⟨H⟩≤1/(1−2σ²) and the bound follows. This controls kinetic amplitude from above by 2+O(N^-2), alongside the strict δ lower. For improving the lower towards 2 one would need control of actual covariant spatial/temporal Wilson-Laplacian energy on those ORIGINAL low states; a high-probability small fraction of bad plaquette cells does not bound their eigenmode concentration. One also has an operator alignment within the true soft subspace Π: writing D=A+iB with A=D†D and B Hermitian, H_Π=ΠHΠ,
 Π C_W Π=[A_Π,H_Π]+i{B_Π,H_Π}.
The first part is bounded in operator norm by 2Λμ² and the anticommutator is a uniformly conditioned Sylvester transformation of the actual low overlap kinetic generator since H_Π≥δI. It gives no sign for arbitrary off-diagonal probes not aligned with the original generator.

## Quasi-local smooth weights without multiplying an unbounded inverse error
One can avoid reliance on a sharp spectral projector by taking native smooth polynomial weight f_M(D†D)=(I−D†D)^M, M=ceil((log N)^3). Uniform admitted Wilson sign locality implies for positive exponential weight with Lipschitz slope a below a fixed locality radius, ||(I−D†D)^φ−(I−D†D)||≤C a by absolute row/column sums. Because ||I−D†D||≤1, this gives an exact pointwise kernel bound for f_M of exp[−a(d(x,y)−CM)]; thus the filtered source is quasi-local on a polylogarithmic lattice distance, tending to zero in physical units. The actual signed reader still pairs at adjacent original sites through C_W and the exact filtered two-point S f_M. This is NOT a finite-range approximation to f_M subsequently multiplied by a potentially unbounded S: the complete f_M commutes with the original D all the way through the exact polar identity, so that issue never arises.

On topology-soft σ≤L/N, f_M=1−o(1). For μ²=K log N/M with fixed large K, all high-mode contribution to N_f and K_f is ≤C N⁴ exp(−M μ²)=o(1) by the exact trace formula. This gives ambient E K_M≥c and an upper kinetic ratio 2+O(log N/M)+o(1) in the original normalized gauge law, again uniformly free of inverse-conditioning. It remains a mesoscopically filtered response, not an assertion about the unsmeared local source vertex or a specified physical noncontact separation.

## Sharp remaining kinetic/phase gap
The positive signed reader is locked to the original polar kinetic axis C_W; the actual gauge-dressed long-distance spinor two-point or B08.5 literal χ legs are different probes. The proof does not show nonzero overlap with those probes, an AP temporal-component normalization, a wave residue as p→0, or locality/analyticity of the interacting conditional soft branch. In particular the earlier exact contact 1PI identity could hold on an arbitrary field-averaged covariance with no propagation, and this spectral contraction alone does not bridge it. No independent histories, changed clock, or external comparator were used. No score change.

Companion exact replay: 3,456 rational trace/positivity and inverse-orientation checks on noncommuting positive donor amplitudes; the gauge-law proof is the analytic one above.
