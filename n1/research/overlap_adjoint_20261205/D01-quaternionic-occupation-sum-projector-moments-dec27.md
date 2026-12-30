# Quaternionic occupation sum gives exact lambda-weighted projector moments
Signed 947_breaking_scope, Dec27. Exact finite exterior positivity refinement of paired output norm. Same actual unintegrated λ Ψ_Π, invariant paired coefficient sum, Rectangular and Square. No grade.

Choose any complete quaternionic orthonormal one-particle frame (complex pairs e_i,Je_i), and let Q be the quaternionic isometric occupied column frame of rank m for Π. For subset A of m quaternionic coordinates define c_A=<Ψ_A,Ψ_Π>=det_C Q[A,:]≥0 (complex 2m×2m). The paired determinant equals squared quaternionic volume and satisfies Σ_A c_A=1. More generally multiply each coordinate quaternionic line by positive diagonal weight sqrt(t_i) in the one-particle frame. Quaternionic Gram/Cauchy–Binet identity gives
Σ_A c_A ∏_{i∈A} t_i = det_H(Q† diag(t_i) Q).
Here det_H is the positive Hermitian quaternionic determinant = sqrt(det_C), and Q is orthonormal. Proof via exterior paired orientation and positive diagonal scaling: pair coefficient gains t_i; paired sum equals wedge norm (as previous invariant sum); column Gram has norm factor sqrt(det_C Gram)=det_H Gram. No square of c_A. Differentiating at t_i=1 once yields
Σ_{A∋i} c_A = Tr_H(Q† E_i Q)=⟨e_i,Π e_i⟩_H.
For two distinct i,j, derivative of determinant gives
Σ_{A⊃{i,j}} c_A = Π_ii Π_jj−|Π_ij|_H²,
and higher distinct derivatives the corresponding principal quaternionic minors. Exact arbitrary gauge Π, including reference overlap zero. Therefore original positive unintegrated coefficients C_A=λ c_A obey
λ⟨e_i,Π e_i⟩ = Σ_{A∋i} C_A,
λ⟨e_i,(1−Π)e_i⟩ = Σ_{A∌i} C_A.
For any fixed reference P, summing i over its empty quaternionic frame yields λ Tr_H((1−P)Π)=Σ_A |A∩ker P| C_A; similarly holes. Quaternionic polarization over fixed e_i frames retrieves entire λΠ matrix from these finite actual linear sums.

This gives exact same-history λ-weighted projection moments, not divided graph moments, and could be useful at FIXED finite terminal retained scale where all paired source choices are a finite acceptable set and original C14 gives their actual normalized integral. No replacement by w_P, no determinant ratio. However the sum contains all complete occupations of the retained space. At intermediate scale with growing lattice dimension, no uniform estimate follows by bounding each coefficient separately or multiplying count; this is the extensive occupation-sum obstruction. Partial local occupation sum with outside pairs fixed is a Gaussian conditional projection (apply actual exterior contraction on fixed outside slots); its moments need not equal the unrestricted Π moments. Thus cannot simply use local sums to infer full graph compatibility. No physical D01 completion. Signed.