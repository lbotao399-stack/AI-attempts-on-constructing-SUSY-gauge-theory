# E07: native one-cut comparison is not terminal G2

Source pins (Git blob IDs; no code checkout/write):
- Original AP physical transfer, dca73e7869c364b5a1a712f1da1ce65a6974ef6a, n1/research/stage25_20261124/source_transfer_theorem.md §§5–6, blob 75324f1cb1179284b54652d2eb2dc8f16e2087a5.
- Native #160 cutoff and witness, 784ec6e1, n1/research/cliff40_20261126/10/independent_w2_collar_review/physical_gates_2130/e07_mask/E07_WILSON_REFLECTION_MASK.md, blob 7af0719935f6ef659acd02ba6bd3ba8173ce2413.
- #182 G2, 90104ba37aa3ee0bb7287765d5f58b8563cdecdb, n1/research/closure_gate_20261128/single_step_and_two_cutoff_closure.md §§2, blob 28cee546305a8ba48c112f5002d0123ba99096cf.

The native theorem has T=M_g K M_g on the invariant physical subspace, and
Z_AP=Tr_phys(T^N)>0, 0<kappa<1/6. This is an ordinary AP trace; parity
supertrace would be a different state. For replacing one central bond
factor on one cut, set a_n=∫Wβ χ_n>0, b_n=∫Wβm χ_n. The convolution
eigenvalues of both class kernels on the corresponding irreducible
matrix-coefficient space are a_n/(n+1), b_n/(n+1). Other bond factors are
unchanged. Hence c*=inf_n b_n/a_n gives K_m≥c*K and T_m≥c*T after
congruence and gauge restriction. It is sharp on the native N6 physical
space: for any n take the invariant spatial plaquette character through
the masked bond times Fock vacuum, then pull it back by invertible M_g.
Peter–Weyl on each of the four edges gives quotient exactly b_n/a_n.
If c*>0, trace inequality is Z_m=Tr(T^(N-1)T_m)≥c* Z_AP.

If all b_n≥0 and b_0>0 this proves a positive trivial-mode rank-one floor
even with c*=0. Write e for the normalized gauge-constant×Fock vacuum and
k0>0 for the product of the trivial convolution factors. Then
K_m≥k0|e><e|, T_m≥k0|M_ge><M_ge| and
Z_m≥k0<M_ge,T^(N-1)M_ge>. All statements concern the original full
measure with that verified single cut replacement, not a general coarse
fiber. A negative b_n precludes any such positive semidefinite domination
even after physical restriction, but need not make the *full* trace negative.

Numerical-free replay: with w=χ_1/2 let
P_n(β)=Σ_k(β/2)^k m_(k,n)/k!, where m_(k,n)=binom(k,j)−binom(k,j−1),
j=(k−n)/2 (zero if j is not an allowed integer). This follows by discrete
reflection for tensor-product multiplicities. m_(k,n)≤2^k, bounding the
remaining Taylor series by its next term over 1−β/(K+2).
For m(w)=1−c exp[−δ(1−w)], b_n has the sign of
exp(δ)P_n(β)−cP_n(β+δ). check.py uses exact fractions with K=104,
reproduces native β8, δ=1/2, c=1, n=4, and gives a strictly positive
mask control c=1/2, n=24 with a still negative transfer coefficient.
Replays distinguish an all-mode relative bound from a rank-one floor.

G2 is a separately normalized, terminal physical scalar. Given an
actual raw trace identity and its vacuum extraction Z_red=q_a Z_AP,
spectral rescaling T/λ0 only proves Z_red≥q_a λ0^N. It does not certify
the missing uniform lower bound on this actual scale-dependent quantity.
The two-state exact replay T=diag(1, 1/2), q_N=4^(−N) shows this fallacy
already for a strictly positive trace with normalized λ0=1. Under actual
normalized no-mask blocking, integration over the entire coarse space
preserves the raw partition; replacing it by any one fixed-fiber,
restricted, or vacuum-subtracted scalar requires its own identity.
No result here closes native G2, supplies a hard fiber comparison, or
moves the condition out of the hypothesis line.
