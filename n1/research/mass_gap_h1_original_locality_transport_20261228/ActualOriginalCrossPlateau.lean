import XuGap.ActualOriginalPlateauExact
import XuGap.ActualOriginalUniformColumn
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (S : JointSpectrum H) (e : ℕ→ℝ) (he : ∀ i, 0≤e i) (hp : ∀ i, 0<e i)

omit [CompleteSpace H] in
include hp in
theorem originalPlateau_tail_of_column (Q : H→L[ℂ] H) (n i : ℕ) (δ : ℝ)
    (hQ : ‖Q-S.cut (e i*n)*Q‖≤δ) :
    ‖S.read (auxSymbol (upperEnergyRamp n 0) (e i))*Q-Q‖≤2*δ := by
  have h : ‖S.read (auxSymbol (upperEnergyRamp n 0) (e i))*Q-Q‖ ≤
      2*(δ*(1+(n:ℝ)))/(1+(n:ℝ)) :=
    originalPlateau_tail_bound S e hp Q n i (δ*(1+(n:ℝ))) (by
      convert hQ using 1
      field_simp)
  convert h using 1
  field_simp
  ring

variable (F FA G : ℕ→Module.End ℂ S.resolution.smooth)
  (hFA : ∀ i (x y : S.resolution.smooth), ⟪(F i x:H),(y:H)⟫_ℂ=⟪(x:H),(FA i y:H)⟫_ℂ)
  (hF : ∀ l m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i v, ‖originalNativeFieldBlock S e F l m i v‖ ≤ C*‖v‖)
  (hFt : ∀ (m : ℕ) (δ : ℝ), 0 < δ → ∃ N : ℕ, ∀ n k, N ≤ n → N ≤ k →
      ∀ i v, ‖originalNativeFieldBlock S e F n m i v-originalNativeFieldBlock S e F k m i v‖ ≤ δ*‖v‖)
  (hG : ∀ l m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i v, ‖originalNativeFieldBlock S e G l m i v‖ ≤ C*‖v‖)
  (hGt : ∀ (m : ℕ) (δ : ℝ), 0 < δ → ∃ N : ℕ, ∀ n k, N ≤ n → N ≤ k →
      ∀ i v, ‖originalNativeFieldBlock S e G n m i v-originalNativeFieldBlock S e G k m i v‖ ≤ δ*‖v‖)

include hFA hp in
theorem originalNativeCrossPlateau_exact (l n m i : ℕ) (C D : ℝ)
    (hC : ∀ i v, ‖originalUncutColumn S e FA l i v‖ ≤ C*‖v‖)
    (hD : ∀ i v, ‖originalUncutColumn S e G m i v‖ ≤ D*‖v‖) :
    (nativePlateauProductBlock S e (actualOriginalNativeBlocks S e he F hF hFt)
      (actualOriginalNativeBlocks S e he G hG hGt) l n m).data i =
      ContinuousLinearMap.adjoint (originalBoundedColumn S e FA l C hC i) *
        (S.read (auxSymbol (upperEnergyRamp n 0) (e i))*originalBoundedColumn S e G m D hD i) := by
  let B := actualOriginalNativeBlocks S e he F hF hFt
  let D' := actualOriginalNativeBlocks S e he G hG hGt
  let Q := originalBoundedColumn S e FA l C hC i
  let R := originalBoundedColumn S e G m D hD i
  let P := S.cut (e i*(n+2:ℕ))
  let A := S.read (auxSymbol (upperEnergyRamp n 0) (e i))
  have h1 : B.data l (n+2) i = ContinuousLinearMap.adjoint Q * P := by
    ext v
    change originalNativeFieldBlock S e F l (n+2) i v =
      ContinuousLinearMap.adjoint Q (P v)
    exact (originalBoundedColumn_adjoint S e F FA hFA l (n+2) i C hC v).symm
  have h2 : D'.data (n+2) m i = P * R := by
    ext v
    rfl
  change B.data l (n+2) i*(A*D'.data (n+2) m i) = _
  rw [h1,h2,mul_assoc,← mul_assoc A P]
  have ha : A*P=A := originalPlateau_cut_right S e hp n i
  have hb : P*A=A := originalPlateau_cut S e hp n i
  rw [ha,← mul_assoc P A,hb]

include hFA in
theorem originalNativeCrossProduct_exact (l m i : ℕ) (C D : ℝ)
    (hC : ∀ i v, ‖originalUncutColumn S e FA l i v‖ ≤ C*‖v‖)
    (hD : ∀ i v, ‖originalUncutColumn S e G m i v‖ ≤ D*‖v‖)
    (v : H) :
    (ContinuousLinearMap.adjoint (originalBoundedColumn S e FA l C hC i) *
      originalBoundedColumn S e G m D hD i) v =
    originalNativeFieldBlock S e (fun i => F i * G i) l m i v := by
  apply ext_inner_left ℂ
  intro u
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.adjoint_inner_right,
    originalBoundedColumn_apply,originalBoundedColumn_apply]
  change ⟪(FA i (originalSmoothCut S (e i*l) u):H),(G i (originalSmoothCut S (e i*m) v):H)⟫_ℂ =
    ⟪u,S.cut (e i*l) (F i (G i (originalSmoothCut S (e i*m) v)))⟫_ℂ
  rw [← originalCut_hermitian S (e i*l)]
  have hs := congrArg (starRingEnd ℂ) (hFA i (G i (originalSmoothCut S (e i*m) v))
    (originalSmoothCut S (e i*l) u))
  rw [inner_conj_symm,inner_conj_symm] at hs
  exact hs.symm

#print axioms XuGap.ActualUltraPreHilbert.originalPlateau_tail_of_column
#print axioms XuGap.ActualUltraPreHilbert.originalNativeCrossPlateau_exact
#print axioms XuGap.ActualUltraPreHilbert.originalNativeCrossProduct_exact
end ActualUltraPreHilbert
end XuGap
