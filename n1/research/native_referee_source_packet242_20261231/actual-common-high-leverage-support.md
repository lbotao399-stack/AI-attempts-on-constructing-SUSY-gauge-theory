# Continuation of rank-free Fourier source (#2392)

U13 independently narrow accepted §4 below. The prior actual Fourier/old inverse source and its scope are unchanged.

## 4. Derive common concentrated output support, and finite old range outside

The estimate in §1 also holds for vectors y of norm ≤1 (same proof, since rank-one Gram and the density bound use no normalization). Let P be any actual projection and let R be the left-singular subspace of X=C_I P with singular values ≥α, 0<α≤1. Alternatively R can be the actual own spectral |C_I|≥α. For every unit w∈R there is v with ||v||≤α^-1 and C_Iv=w, by the genuine truncated singular inverse (v∈ran P in the first case). Rank R≤rank P in the first case, so no enlarged constrained rank need be assumed there.

Set n_R(x)=Tr(P_x R), deterministic threshold h=a⁴ B0², and adaptive H={x:n_R(x)>h}. Its true site volume satisfies |H|≤rank(R)/h. For each unit w∈R, let y=(1−P_H)w. Pointwise density n_y≤h and ||n_y||₁≤1. By counting-measure interpolation,
||n_y||_{4/3}≤||n_y||₁^{3/4}||n_y||∞^{1/4}≤a B0^{1/2}.
Moreover ||y||²=<y,w>=<y,C_Iv>, hence
||y||^4≤α^-2 ||C_I y||².
The §1 proof gives a common pointwise upper bound on ||C_Iy||² for all such y, before any expectation or adaptive choice. Thus exact weighted estimate
E_m[F_I ||(1−P_H)R||op^4]≤P_N α^-2 B0^{1/2} ρ.
Choosing B0=ρ^-δ, α=ρ^ε and η=ρ^ζ gives weighted event mass E F_I 1_{||(1−P_H)R||op>η}≤P_N ρ^{1−δ/2−2ε−4ζ}. For all small fixed positive δ, ε, ζ with δ/2+2ε+4ζ<p this event paid under raw near-mass cap. On complement strong simultaneous operator localization and |H|/V≤C rank(R)ρ^{2δ}; for residue-subpower rank(R) it is a truly small residual fraction of the physical lattice. Crucially this is derived, not a prior localization hypothesis.

Apply to P=E_U true native c≤Cm. Then ||(1−P_H) C_I P||≤η+α, since split by true left singular projection R (X contraction). C0=mK_mΓ, C0−C_I=mΔΓ rank≤2k, C0 restriction to E_U uniformly invertible with norm C_* for inverse. Consequently pointwise
||(1−P_H)P − (1−P_H)(C0−C_I) (C0|_{P})^-1 P||≤C_*(η+α).
The second term is an actual rank≤2k map. Singular minmax gives all singular values of (1−P_H)P after its first 2k ≤C_*(η+α). Thus native near-mass range outside an adaptive sparse-volume H has at most the fixed old-rank non-small directions, without assuming coherent split, actual C_I global rank, or local co-location. Sparsity needs rank(R)≪B0², e.g. actual desired near-mass rank residual-subpower; if rank(R) huge, only the localization estimate and finite rank approximation outside H remain, not a small-volume conclusion.

This H may occupy a residual-small but physically enormous number of sites, not a subcritical microscopic box. Projector P_H need not commute native E_c; independent native heights can mix the concentrated and fixed-old outside directions. This is a rigorous necessary concentration/finite-rank structure in the remaining branch, not level-gap suppression. No raw proof of generic balanced saturated top-top.
