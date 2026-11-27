# One actual conditional spatial link: retained K and full F11, no thermal proxy claim

Fixed original β8 N_s=N_t=6 AP, a=2κ=.25 (bare m=0), actual original spatial Wilson and one-particle matrix from e07_one_particle_gaussian. Fix all spatial links outside one native x-directed link e to identity at EACH end of the retained K kernel. This is an explicitly conditioned deterministic outside field, not averaging these fields under the full law. Factoring constant spectator kernels leaves the literal normalized one-link convolution K_e at β8 with q1=I₂(8)/I₁(8)>.8.

Write U_e=(w,v)∈SU2 quaternion, w²+||v||²=1. The exact native magnetic source f(U_e) is homogeneous linear in v, since each directed clover leaf using e is U_e or U_e^-1, with all other leaves trivial. Its real squared coefficient Gram is 2I on v (checked on the actual native geometry and spin row). Four spatial plaquettes touch e, so v_W(U_e)=exp(-32+32w). Define g=K_e[v_W F_11 f], where F_11 is the full original one-particle Gaussian block with actual covariant hopping and pairing, not low-hop approximation. Since f lies in the single fundamental character sector, K_e f=q1 f. The proven pointwise F_11 floor c = d_free(.25)·(.25)/(1+3*.25) >= 1e−31/8 gives
   <f,g> = q1∫ v_W f† F_11 f >= q1 c J,  J=∫v_W||f||².
Cauchy with the actual positive metric v_W yields
   ∫ v_W ||g||² >= (q1 c J)^2 / ∫ v_W^-1 ||f||² = q1² c² e^-64 J.
The last identity is inversion of the scalar coordinate w to −w, preserving Haar and ||f||². The Haar S³ tilted second moment gives J=12 e^-32 I₂(32)/32² >7e−4 by exact positive Bessel/exp bounds. Therefore the **actual one-link interleaved retained contribution** ∫v_W||g||² >1e−96. It is not a warmup or an approximate integral, and no sample was used. Adding the outer Fock pointwise floor as in e07_one_particle_gaussian also bounds the corresponding conditional B3 source amplitude, but there is no positive-measure lower on the omitted exterior from holding it fixed, and no estimate of physical Z. Do not exponentiate this local result into the global spatial lattice or infer ABS sign.

## Exact low-rank original Gaussian implementation for a single link
Original B_space is real symmetric, A is complex skew. Let
   ℳ=[[B_space,A],[-A†,B_space]],  S=B_space + A† B_space^-1 A.
Its Hermitian part is diag(B_space,B_space)>0; det ℳ=det B_space det S>0, and (ℳ^-1)_22=S^-1. Thus exact F11 = a sqrt(det ℳ) (ℳ^-1)_22. Varying only link e changes B_space and A only in the endpoint site pair (each site six spin/color components), so ℳ=ℳ_0+P Δ(U_e) P† with P at most 24 columns (two sites × six × two doubled blocks). Updates are polynomial in real quaternion coordinates via native adjoint. With precomputed G=P†ℳ_0^-1 P, use det ratio det(I+ΔG) and
 ℳ^-1 b=ℳ_0^-1 b−ℳ_0^-1P (I+ΔG)^-1 Δ P†ℳ_0^-1 b.
This never inverts the potentially singular Δ itself. Precompute base solves for P and the three coefficient vectors b=(0,f_i), then any actual quadrature abscissa reduces to a 24-dimensional solve and sparse vectors. This is an executable structural reduction (base program not materialized here); the local positive margin above does not depend on computing this inversion. On rational quaternion inputs all matrices before the scalar sqrt have rational real/imaginary coefficients. To promote to a numerical integration certificate, use directed matrix residuals, positive det square-root enclosure and true local kernel, not independent gauge-path marginals.

Receipt checks original geometry and exact lower. No new samples/Fock full solve, no large gauge basis, no Git.
