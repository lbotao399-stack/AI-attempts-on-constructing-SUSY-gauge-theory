# Exact full-source to native thermal BB bridge, with first numeric gap

Original β8,N_s=N_t=6 AP signed Wilson–Majorana at m=0, a=1/4. Same physical zero-momentum native lower magnetic spinor f, ||f||²=486, λ=q1⁴, K divided by its spatial-link vacuum factors. Use e07_one_particle_gaussian, e07_two_projector_gate and e07_F11_full_exterior. Let v=v_W, W11=F11 (original positive one-particle Gaussian), h=vW11 f, g=K h. The full two-kernel source amplitude is L=<f,V K V K V f>. For any verified lower L_lb≤L, the same physical adjacent projection yields
   G1 >= λ L_lb²/(216·486·Z),
with Z=Tr_phys[(K^(1/2)V K^(1/2))^6], exactly the original physical AP denominator. This is a sufficient lower for the full spin-summed native BB(1).

The tempting choice L_lb=∫ v g†F11 g is NOT known to be a lower. For odd output u=K V f including high occupations, F mixes odd degrees and cross terms may have either sign. The prior simple outer lower kept Γ's degree-1 contribution after E†, which gives L≥∫v detB·g†M_one g ≥(d_free/7)∫v||g||² (M_one=a B^-1). F11 is exact for h because f itself is one-particle, not necessarily for a subsequent contraction against full odd u. The rigorous improved bridge below avoids this off-diagonal error entirely.

## Exact outer dual probe avoids Fock truncation
Let u=K V f full odd, L=<u,V u>. By weighted Cauchy with the literal f, define M=<f,V f>=<f,h> and J_full=<Vf,K V f> (positive), to obtain
   L >= |<f,V u>|² / <f,Vf> = J_full²/M.
K preserves Fock occupancy, so J_full >= J11=<h,K h> with h exactly vF11 f and no sign assumption across fields (higher occupation K quadratic forms nonnegative). Thus directly
   G1 >= λ J11^4 /(216·486·Z M²).
This replaces the coarse outer uniform F11 floor and needs only the exact same one-particle two-point K quadratic form, not a dense Fock output. If only the previous eigenprojection J11>=λ M²/486 is used, it exactly reduces to scalar Jensen m1³; no new claim for size. But evaluating actual J11 via controlled block/character contraction could improve it without carrying any exterior inverse or needing off-diagonal Fock mixed tensors.

The old unconditional source norm floor L_g/Z_s³>1e−149, Z_s=∫v, cannot close by simply taking L≥(d_free/7)L_g. Setting r=Z/Z_s^6, using that bound with G1>1e−158 requires r<λ d_free² 10^-140/(216·486·49), whereas original vacuum gives r≥d_free^6. Exact arithmetic at a=.25 checks d_free∈(10^-31,10^-30); the best such floor yields <1e−180 even if r reaches its vacuum floor. Even if r is known exactly, this particular certificate is too small. A scalar L_g lower greater than 2.1e−138 would be necessary to clear the target even at the analytic vacuum minimum; actual r may require much more.

## Exact normalizer conversion and actionable test
Eliminate auxiliary Z_s entirely. In the original dimensionless normalization, D_h=a D_native, Pf_h=a^7776 Pf_native (12·6^4 real Majorana components). The fixed no-hopping orientation and ordinary physical Gauss thermal trace agree with native AP oriented Pf. The normalized K adds division by λ0 for each temporal plaquette (648 per time ×6), λ0=e^-8 I1(8)/4. Thus
   Z = a^7776 λ0^-3888 Z_native,
   Z_native = ∫ e^-8S_W Pf_native under product normalized SU2 Haar.
No boundary or Fock-doubling factor is inserted; gauge holonomy integration implements Gauss. A certified upper on the same Z_native, or original Z_abs since Z_native≤Z_abs, could serve as a conservative physical normalization for the above **signed** proof; this is not changing its denominator measure. Exact rational series put a^7776 λ0^-3888 between 10^1050 and 10^1052 at m=0. No bound on Z_native or Z_abs tight enough is currently verified in this lane.

Collect (i) a proven lower on J11=<vF11 f, K vF11 f>, retaining full f cross interference, (ii) a same-input upper on M (one-slice positive form), (iii) same-regulator Z_native upper. Then use J11^4/M² directly against the threshold. In Z_s metrics equivalently require (J11/Z_s²)²/(M/Z_s) > sqrt(216·486 r/λ) 10^-79; Z_s itself is not needed in a direct raw Pauli/Gauss calculation. Only the loose-case obstruction and normalization constants are replayed, not the required integrals. No new verified BB or ABS sign, no sample/Git.
