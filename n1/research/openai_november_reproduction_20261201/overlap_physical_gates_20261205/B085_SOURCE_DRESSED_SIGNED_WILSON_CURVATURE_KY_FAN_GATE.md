# B08.5: native signed Wilson curvature as a source-dressed Ky Fan gate

Original admitted adjoint overlap, AP shifts, coarse contact and normalized gauge law throughout. Set M=-I+L+Σ_i γ_i d_i, L=Σ_i L_i, L_i=I-(T_i+T_i†)/2 and d_i=(T_i−T_i†)/2, with Wilson height one as in the canonical main plaquette count. S=|M|, V=M S^-1, D=(I+V)/2. S is uniformly bounded; the admitted Wilson gap is not a gap of D. Define J=(I+S)^-1/2(I−D†).

## Exact local signed contraction

Use M=(2D−I)S and D+D†=2D†D. If R=S−I, then L=2D†D−R+DR+RD†. Complete the square −R+DR+RD†=DRD†−(I−D)R(I−D†). Since (I+S)^-1/2(M†M−I)(I+S)^-1/2=R, obtain the exact form
  L=D(I+S)D†−J†(M†M−I)J.
It is valid at an overlap zero. No scalar modulus or gauge average has been applied to the curvature.

For a_i=I−T_i, canonical M†M−I=G_++C, with G_+=Σ_{i<j} a_i† L_j a_i≥0 and signed C=Σ_{i<j} C_ij, where
  C_ij= (1/2)a_i†[a_i,L_j]+adj
        + γ_j[L_i,d_j]+γ_i[L_j,d_i]−γ_iγ_j[d_i,d_j].
For the first equality, directional terms cancel by (L_i+γ_i d_i)†(L_i+γ_i d_i)=2L_i. The scalar pair has {L_i,L_j}−a_i† L_j a_i=(a_i†[a_i,L_j]+adj)/2; expansion yields the other terms with precisely the displayed signs. Each term is a true parallel-transported native signed plaquette path difference (AP seams included) by expanding the shift commutators. Consequently
  Tr Ω L ≤ (1+||S||) Tr Ω D†D − Tr C J Ω J†
for every positive Ω. This is the actual curvature contraction with the dressed source/low-mode density, not the bare spin trace of C. In particular the three explicit spin channels have zero trace only when their actual partial spin polarization of JΩJ† is zero, a property not inferred for literal source readers. The scalar channel includes a gradient: if K_i=[a_i,L_j], its signed quadratic form is Re⟨a_i w,K_i w⟩, with ||K_i w||²≤C Σ_x W_geo(x)²||w(x)||² by finite path expansion. One can trade this scalar term for ε⟨w,Lw⟩+C_ε⟨w,W_geo²w⟩ in a controlled estimate; it is a bound for the dressed w, not an absorption into ⟨u,Lu⟩ without further work.

## Source-localized physical rank via Ky Fan, and cancellation before absolute values

Let H=ΓA and E remove one actual lowest Kramers pair in the original source body. Let Π_g=E 1_(H²≤g²/b²) (which is a reducing spectral projection on the remaining H²) and choose any actual gauge-covariant positive contraction F, allowed to depend on the native source profiles and links. Define Ω_g=Π_g F Π_g, m_g=Tr Ω_g, X_g=−Tr C JΩ_gJ†. Good examples F=f†f/||f||² for a literal local profile or its exact normalized source row; no claim that every mixed mark has only this term. With A=D+αP, α~b^-1, Tr Ω_g D†D ≤ C(g²+1)b^-2 m_g using ||Du||²≤2||Au||²+2α²||Pu||² on this spectral subspace.

The true covariant heat count gives N_L(y)≤C(1+b⁴ y²). Fill the ordered eigenvalues of L with occupancies at most one (taking the diagonal of Ω_g in that eigenbasis); their total occupancy is m_g. Thus Tr Ω_g L≥c b^-2 m_g^(3/2)−C b^-2 m_g, by summing λ_k≥c b^-2√k for k beyond the finite zero/low threshold. This applies to any real m_g, by filling floor(m_g) slots. Combining,
   c m_g^(3/2) ≤ C(1+g²)m_g + b² X_g.
The exact nonnegative G_+ term may optionally remain on the left to strengthen this gate.

Let w be any original positive raw weight, in particular p_A or the literal D2, and M_w=∫ Ww/Z_A (no switch to a new partition). Denote signed integrated X by X_w=∫ Ww X_g/Z_A and Y_w=∫ Ww m_g/Z_A. Jensen / Hölder give
   c (Y_w/M_w)^(3/2) ≤ C(1+g²)Y_w/M_w + b² X_w/M_w
when M_w>0, and zero-valued conventions otherwise. Therefore
   Y_w ≤ C(1+g⁴) M_w + C M_w^(1/3)(b² X_w)_+^(2/3).
Unlike a pointwise spectral supremum or a modulus on each plaquette, this puts the positive part **after** integration under the actual marked law, preserving signed angular cancellations across histories. The contraction is computable by local plaquette-path terms against the actual dressed density J Ω_g J†. Translation covariance alone does not remove spin-polarized local path contractions. Original X_w at physical scale is not estimated here.

For each g≤1 the literal one-deflated Φ_p price has p_A Φ_p≤D2 on its diagonal spectral slots (g2 is the lowest retained singular pair). For higher dyadic g, p_A Φ_p≤C p_A g^-2(p+1) on a shell. Hence the physical *localized* trace p_A Tr F E Φ_p(H²) integrated at unchanged Z_A is bounded by the above native D2 gate at g=1 and native p_A gates at dyadic g≥2 with weights O(g^-2(p+1)). This works also for F=I, giving the previous global trace. Raw null limits retain exactly the unchanged spectral Pfaffian cancellation, or use compatible ε flooring of actual nulls only and pass to the limit; inequalities on regular histories suffice when their complement is Haar-null. The needed weighted sums of signed X_w and the original D2 anchor remain open. No score or ambient estimate is claimed.