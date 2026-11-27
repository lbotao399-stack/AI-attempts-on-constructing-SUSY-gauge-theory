# Original signed E07 BB: normalized short-time and source-weighted L² gates

Match e07_midpoint_positive and e07_beta8_actual_hop_margin: original N6 β8 AP oriented signed Wilson–Majorana, physical gauge projector, spatially summed native magnetic clover, Cγ0. Use a=2κ=1/(4+m) in [1/5,3/10]. All B sources lie within one spatial slice, so original B time1 and time2 remain separated from source0. This does NOT hold for D4 with electric-clover support. No sampling, no Git.

Let G_j=(a/(216 Z)) sum_k Tr_phys(A_k† T^j A_k T^(6−j)). Positive same T and signed denominator throughout, not a pointwise inverse or independent absolute law. For j=1..5, G_j is exact original signed native BB at offset j, by chronological coherent insertion and ensemble translation invariance. G_0 is the coincident *operator product* of individually mapped linear sources, NOT the coincident native Grassmann composite; one must never use raw two-point t0 to measure it (source theorem dca73e... Eq.10). We only need an operator norm bound on G_0.

Every magnetic bivector is diagonal in the native γ0 two-spinor blocks, with real projection row inner products Re[(σ_iσ_j)_(k,:) (σ_lσ_m)_(k,:)†]=δ_(ij,lm) over the three spatial pairs. Real clover components and Fro inequalities therefore give ||f_k(U)||² <= 216*(3·2²)=2592 for each of the four magnetic spin rows, each purely ψ or purely barψ. Native coherent source theorem Eq.(17) gives ||A_k||² <=16 max(1/(1−3a),(1+3a)/a²) ||f_k||² <=16·40·2592. The same source map and lift to physical Hilbert preserve the bound; then G_0≤(0.3/216)·4·16·40·2592=9216.

Using an eigenbasis T e_i=t_i e_i, each G_j is a Mellin moment sum with nonnegative weights |A_ij|² t_i^6 and argument (t_l/t_i)^j (equivalently exchange names i,l); Hölder makes it log-convex. Applying the 0,3 endpoint interpolation:
    G_3 >= G_1³/G_0²,  and  G_3 >= G_2^(3/2)/sqrt(G_0).
Thus an **independent signed** certificate G_1>1e−158 implies G_3>1e−482; alternatively G_2>1e−321 implies G_3>3e−484. Each exceeds the existing Cγ0 BB signed-vs-ABS absolute error 1.413e−484 in the narrow physical mass deck, if actually certified. The offset shifts the task to a spatially local one- or two-step Wick insertion without a commutator. It does not by itself furnish a numerical lower.

## Alternative normalized source-weighted spectral cut
For mid-time combine both orientations: E=(G_0+G_6)/2 = (a/(432 Z)) Σ_(k,i,j)(t_i^6+t_j^6)|A_k,ij|². Use those nonnegative terms normalized into a probability ν when E>0. Then G_3 = E E_ν sech(3 |log(t_i/t_j)|). Two useful exact tests are:
    G_3 >= E exp[−3 E_ν |log(t_i/t_j)|] (if mean finite);
    G_3 >= E ν{|log(t_i/t_j)|<=R}/cosh(3R).
This bypasses the raw lattice Fock vacuum lower cost and does not ask for a global spectral gap of compact T. It asks for physically weighted low transition energy instead. For example E>=1e−12 and E_ν |log ratio|<=360 suffice for G_3>1e−482; neither assumption is presently verified. Can replace E and ν by directly certified signed transfer weighted trace sums; a gauge-fixed AP pointwise field, global operator norm, raw source cap, or Markov ESS does not solve this.

The needed extra input is not optional: on a single CAR mode with T=diag(1,r), A=c, norm1 and E=1/2 for all r>0 (omit common a/(216)), G_3=r³/(1+r^6)→0. So equal-time CAR and injectivity alone do not yield a normalized positive numerical bound. This is a test of the logical shortcut, NOT a physical counterexample at β8. In the genuine gauge operator, character tails also decay, so a volume-independent inverse on the entire sector is impossible; the actual magnetic-source-weighted transition still might obey a strong bound. No evidence currently reaches the ABS denominator; no new D4 sign.
