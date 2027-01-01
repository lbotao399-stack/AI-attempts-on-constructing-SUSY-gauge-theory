import ActualOldFittedInverseTransportQuarter432

/-! Fixed actual chosen reference r_d and release q(d).
One-renormalization Step2 uses a_r^-4 𝓛^-1 e_q.
Original Columns (5),(6) bounded forward matrices at these
finitely many admitted steps yield a uniform coordinate bound,
not an all-depth inverse bound. The true Short-distance e_q
bound is retained as the actual source at q. -/
noncomputable section
open scoped BigOperators
open LatticeGap LatticeDag LatticeDag.Symmetry LatticeCharacter Recon.Quarter
open LatticeDag.Ordered LatticeDag.OneMap OrderedIndex
namespace WeightTurn

variable (W:ActualOldFittedInducedColumnCoordinates432)

def actualOldForwardColumnProduct432 {V:Type*}[AddCommGroup V][Module ℂ V]
    (L:List (V≃ₗ[ℂ]V))(v:V):V:=
  L.foldr (fun M x=>M x) v

theorem actualOldForwardColumnProductInverse432 {V:Type*}[AddCommGroup V][Module ℂ V]
    (L:List (V≃ₗ[ℂ]V))(v:V):
    actualOldOrderedColumnInverse432 L (actualOldForwardColumnProduct432 L v)=v:=by
  induction L generalizing v with
  | nil=>rfl
  | cons M L ih=>
    change actualOldOrderedColumnInverse432 L (M.symm (M (actualOldForwardColumnProduct432 L v)))=v
    rw [LinearEquiv.symm_apply_apply,ih]

theorem actualOldOrderedColumnInverseLinearScale432 {V:Type*}[AddCommGroup V][Module ℂ V]
    (L:List (V≃ₗ[ℂ]V))(c:ℂ)(v:V):
    actualOldOrderedColumnInverse432 L (c • v)=c • actualOldOrderedColumnInverse432 L v:=by
  induction L generalizing v with
  | nil=>rfl
  | cons M L ih=>
    change actualOldOrderedColumnInverse432 L (M.symm (c • v))=
      c • actualOldOrderedColumnInverse432 L (M.symm v)
    rw [map_smul,ih]

/-- 𝓛=M_{r,q}^{-4} times actual inverse-step product in
application order. I_q uses its inverse, equal to the
reverse forward product with reciprocal scalar. -/
theorem actualOldScaledColumnInverseForward432 {V:Type*}[AddCommGroup V][Module ℂ V]
    (L:List (V≃ₗ[ℂ]V))(c:ℂ)(hc:c≠0)(M:V≃ₗ[ℂ]V)
    (hM:∀v,M v=c • actualOldOrderedColumnInverse432 L v)(v:V):
    M.symm v=c⁻¹ • actualOldForwardColumnProduct432 L v:=by
  apply M.injective
  rw [LinearEquiv.apply_symm_apply,hM,actualOldOrderedColumnInverseLinearScale432,
    actualOldForwardColumnProductInverse432,smul_smul,mul_inv_cancel₀ hc,one_smul]

/-- A true finite matrix row-sum cap, derived from the original
actual M_s entries, is the max-coordinate linear bound used
for the finite fixed-stage product. -/
theorem actualOldColumnMatrixRowBound432 {K:Type*}[Fintype K]
    (M:(K→ℂ)→ₗ[ℂ](K→ℂ))(a:K→K→ℂ)
    (hM:∀x j,M x j=∑i,a j i*x i)
    (B C:ℝ)(hB:0≤B)(hC:0≤C)(hRow:∀j,∑i,‖a j i‖≤B)
    (x:K→ℂ)(hx:∀i,‖x i‖≤C)(j:K):
    ‖M x j‖≤B*C:=by
  rw [hM]
  calc
    _≤∑i,‖a j i*x i‖:=norm_sum_le _ _
    _=∑i,‖a j i‖*‖x i‖:=by simp [norm_mul]
    _≤∑i,‖a j i‖*C:=Finset.sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (hx i) (norm_nonneg _)
    _≤B*C:=by rw [Finset.sum_mul];exact mul_le_mul_of_nonneg_right (hRow j) hC

theorem actualOldForwardColumnProductBound432 {K:Type*}
    (L:List ((K→ℂ)≃ₗ[ℂ](K→ℂ)))(B C:ℝ)(hB:0≤B)(hC:0≤C)
    (h:∀M∈L,∀v:K→ℂ,∀c:ℝ,0≤c→(∀j,‖v j‖≤c)→∀j,‖M v j‖≤B*c)
    (v:K→ℂ)(hv:∀j,‖v j‖≤C)(j:K):
    ‖actualOldForwardColumnProduct432 L v j‖≤B^L.length*C:=by
  induction L with
  | nil=>simpa [actualOldForwardColumnProduct432] using hv j
  | cons M L ih=>
    change ‖M (actualOldForwardColumnProduct432 L v) j‖≤B^(L.length+1)*C
    rw [pow_succ,mul_comm (B^L.length) B,mul_assoc]
    exact h M (by simp) _ _ (by positivity)
      (fun k=>ih (fun S hS=>h S (by simp [hS])) k) j

/-- Exact actual half-coordinate price with uniform bound in i,N
on the fixed reference interval. The scalar c is the actual
nonzero Columns (7) scalar, not an optimized normalization. -/
theorem actualOldFittedHalfCoordinateFromActualBounds432(d i N:ℕ)(v:Label)
    (L:List ((Fin (W.n d)→ℂ)≃ₗ[ℂ](Fin (W.n d)→ℂ)))
    (M:(Fin (W.n d)→ℂ)≃ₗ[ℂ](Fin (W.n d)→ℂ))(c:ℂ)(hc:c≠0)
    (hM:∀x,M x=c • actualOldOrderedColumnInverse432 L x)
    (hTransport:∀x,W.transport d i N x=M.symm x)
    (B C:ℝ)(hB:0≤B)(hC:0≤C)
    (hStep:∀S∈L,∀v:Fin (W.n d)→ℂ,∀c:ℝ,0≤c→(∀j,‖v j‖≤c)→∀j,‖S v j‖≤B*c)
    (hFit:∀j,‖(W.B d i N).symm (W.A d i N v) j‖≤C)(j:Fin (W.n d)):
    ‖actualOldFittedHalfCoordinate432 W d i N v j‖≤
      ‖W.referenceInvFourth d‖*‖c⁻¹‖*B^L.length*C:=by
  unfold actualOldFittedHalfCoordinate432
  rw [hTransport,actualOldScaledColumnInverseForward432 L c hc M hM]
  simp only [Pi.smul_apply,norm_smul]
  have hh:=actualOldForwardColumnProductBound432 L B C hB hC hStep
    ((W.B d i N).symm (W.A d i N v)) hFit j
  calc
    _≤‖W.referenceInvFourth d‖*(‖c⁻¹‖*(B^L.length*C)):=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (norm_nonneg _)) (norm_nonneg _)
    _=_:=by ring

end WeightTurn
