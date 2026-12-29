import PhysicalSelection.SpectralWard

/-! The zero-energy compression is multiplicative on separated chiral
insertions. This takes place on the entire original Hilbert space. -/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap.NativeSchwartz
set_option maxHeartbeats 2600000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H} (S : Superalgebra J.resolution.smooth)
    (gen : ∀ j, IsTranslationGenerator J j (S.P j)) {Ω : H}
    (ground : J.cut 0 Ω = Ω) (unit : ‖Ω‖ = 1)
local notation "D" => J.resolution.smooth
local notation "E" => J.cut 0

include gen ground unit in
theorem ground_product {X Y : H →L[ℂ] H}
    (ha : boundedChiral S X) (hb : boundedChiral S Y)
    {a : FourMomentum → ℂ} (hz : BoundedSymbol a) {v : H} (hv : E v = v) :
    E (X (J.read a (Y v))) = a 0 • E (X (E (Y v))) := by
  apply ext_inner_left ℂ
  intro u
  let x : D := (J.input 0).includeBand u
  let y : D := ⟨v,by rw [← hv]; exact J.cut_smooth 0 v⟩
  have hx : E x = x := (J.cut_band 0).idem u
  have hl (i) (w : D) : ⟪ContinuousLinearMap.adjoint X (x:H),(S.bar i w:H)⟫_ℂ = 0 := by
    rw [ContinuousLinearMap.adjoint_inner_left,← ha,(ground_kill S gen x hx i).1,
      Submodule.coe_zero,inner_zero_left]
  have hr (i) (w : D) : ⟪(S.Q i w:H),Y y⟫_ℂ = 0 := by
    rw [hb,(ground_kill S gen y hv i).2,Submodule.coe_zero,map_zero,inner_zero_right]
  rw [inner_smul_right,← (J.cut_band 0).hermitian,← (J.cut_band 0).hermitian,
    ← ContinuousLinearMap.adjoint_inner_left X,← ContinuousLinearMap.adjoint_inner_left X]
  exact ground_read S gen _ _ hl hr ground unit hz

omit [CompleteSpace H] in
theorem ground_smoothed {r : ℝ} (hr : 0 < r) (v : H) :
    smoothed J hr (E v) = (J.input 0).includeBand v := by
  apply Subtype.ext
  change J.read (heat r) (E v) = E v
  rw [ground_symbol ((J.cut_band 0).idem v) (heat_bounded hr.le),heat_zero,one_smul]

theorem heat_corner (A : PointForm J.resolution.pieces)
    {r : ℝ} (hr : 0 < r) {v : H} (hv : E v = v) :
    E (heatInsert A hr v) = physicalPoint A 0 0 v := by
  apply ext_inner_left ℂ
  intro u
  rw [← (J.cut_band 0).hermitian,heat_entry,physicalPoint_element,ground_smoothed]
  have e : smoothed J hr v = (J.input 0).includeBand v := by
    simpa only [hv] using ground_smoothed (J := J) hr v
  rw [e]

include gen ground unit in
theorem ground_heat_product (A : PointForm J.resolution.pieces)
    (ha : ∀ i (u v : D), A.read 0 (S.Q i u) v = A.read 0 u (S.bar i v))
    {r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    {a : FourMomentum → ℂ} (hz : BoundedSymbol a) (h₀ : a 0 = 1)
    {v : H} (hv : E v = v) :
    E (heatInsert A hr (J.read a (heatInsert A ht v))) =
      physicalPoint A 0 0 (physicalPoint A 0 0 v) := by
  rw [ground_product S gen ground unit (heat_ward S gen A ha hr)
      (heat_ward S gen A ha ht) hz hv,h₀,one_smul,
    heat_corner A hr ((J.cut_band 0).idem _),heat_corner A ht hv]

#print axioms XuGap.NativeSchwartz.ground_product
#print axioms XuGap.NativeSchwartz.ground_smoothed
#print axioms XuGap.NativeSchwartz.heat_corner
#print axioms XuGap.NativeSchwartz.ground_heat_product
end XuGap.NativeSchwartz
