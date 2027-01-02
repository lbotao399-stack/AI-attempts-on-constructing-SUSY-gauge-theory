import Su2Exchange.Branches

/-! Exact pushforward to the independent coordinates and equality of the full reconstructed link configurations. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]


open XuGap.Su2Construction.Block XuGap.Su2Construction.Schur XuGap.Su2Construction.Quartic
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open SeaRoots OriginalMeasure OriginalMeasure.Occupied WardGram
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
open scoped Classical Matrix Matrix.L2OpNorm ComplexConjugate
attribute [local instance] slot_nonzero
variable {n : ℕ}

variable [NeZero n]

def rotate (V : Config n) (z : Trunk n → SU2) (y : Remaining n → SU2)
    (e : Remaining n) : SU2 :=
  frameOf V z e.val.val.1 * y e * (frameOf V z (advance e.val.val.1 e.val.val.2))⁻¹

def flatten (V : Config n) (w : Block.Fiber n) :=
  rotate V ((branches n) w).1 ((branches n) w).2

theorem rotate_haar (V : Config n) (z : Trunk n → SU2) :
    MeasurePreserving (rotate V z) (productHaar (Remaining n)) (productHaar (Remaining n)) :=
  measurePreserving_pi (fun _ : Remaining n => gaugeHaar) (fun _ : Remaining n => gaugeHaar)
    (f:=fun e x => frameOf V z e.val.val.1 * x * (frameOf V z (advance e.val.val.1 e.val.val.2))⁻¹)
    (fun _ => two_sided _ _)

theorem fixed_measure (V : Config n) :
    MeasurePreserving (flatten V) (fiberHaar n) (productHaar (Remaining n)) := by
  have hm : Measurable (Function.uncurry (rotate V)) := by
    apply measurable_pi_lambda
    intro i
    have ht (x : Site (n*3)) :
        Measurable (fun z : (Trunk n → SU2) × (Remaining n → SU2) => frameOf V z.1 x) :=
      (measurable_pi_apply x).comp ((frame_measurable V).comp measurable_fst)
    exact ((ht _).mul ((measurable_pi_apply i).comp measurable_snd)).mul (ht _).inv
  have hf := (MeasurePreserving.id (productHaar (Trunk n))).skew_product hm
    (Eventually.of_forall fun z => (rotate_haar V z).map_eq)
  have hs : MeasurePreserving Prod.snd
      ((productHaar (Trunk n)).prod (productHaar (Remaining n))) (productHaar (Remaining n)) :=
    ⟨measurable_snd,by simp⟩
  exact hs.comp (hf.comp (branch_preserves n))

omit [NeZero n] in
theorem rebuild_unique (V : Config n) (a : Block.Fiber n) (U : Config (n*3))
    (hf : ∀ e : Free n, a e = U e.val) (hc : V = path U) :
    rebuild V a = U := by
  apply (coordinates n).injective
  apply Prod.ext
  · funext e
    exact (rebuild_free V a e).trans (hf e)
  rw [coordinate_path,coordinate_path,rebuild_path,hc]

theorem flattened (V : Config n) (w : Block.Fiber n) :
    rebuild V (attach (flatten V w)) =
      SeaRoots.gauge (transport (rebuild V w)) (rebuild V w) := by
  apply rebuild_unique
  · intro e
    by_cases he : e ∈ forest n
    · rw [attach_unit _ he,unit_forest _ e he]
    rw [attach_free _ ⟨e,he⟩]
    unfold flatten rotate
    rw [original_frame]
    change transport (rebuild V w) e.val.1 * w e *
      (transport (rebuild V w) (advance e.val.1 e.val.2))⁻¹ = _
    unfold SeaRoots.gauge
    rw [rebuild_free]
  exact ((same_hard_products (rebuild V w)).trans (rebuild_path V w)).symm

end XuGap.Su2Construction.Exchange
end

/-! A based gauge transformation acts on the eliminated block and fixes the full retained coefficient. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]


open XuGap.Su2Construction.Block XuGap.Su2Construction.Schur XuGap.Su2Construction.Quartic
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open SeaRoots OriginalMeasure OriginalMeasure.Occupied WardGram
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
open scoped Classical Matrix Matrix.L2OpNorm ComplexConjugate
attribute [local instance] slot_nonzero
variable {n : ℕ}

theorem unit_frame (n : ℕ) : frame (1 : Frames n) = 1 := by
  have h := frame_prod (1 : Frames n) 1
  rw [one_mul] at h
  have hc := congrArg (fun x : Op n => star (frame 1) * x) h
  dsimp only at hc
  rw [← Matrix.mul_assoc,cancel_left,Matrix.one_mul] at hc
  exact hc.symm

theorem inverse_frame (g : Frames n) (A : Op n) :
    (turn g A)⁻¹ = turn g A⁻¹ := by
  change (frame g * A * star (frame g))⁻¹ = frame g * A⁻¹ * star (frame g)
  rw [Matrix.mul_inv_rev,Matrix.mul_inv_rev,Matrix.inv_eq_left_inv (cancel_right g),
    Matrix.inv_eq_left_inv (cancel_left g),Matrix.mul_assoc]

variable [NeZero n] {g : Frames (n*3)}

theorem based_mean (hg : roots g = 1) (U : Config (n*3)) :
    mean (SeaRoots.gauge g U) = mean U * star (frame g) := by
  have h := mean_gauge g U
  rw [hg,unit_frame,Matrix.one_mul] at h
  rw [← h,Matrix.mul_assoc,cancel_right,Matrix.mul_one]

theorem based_augmented (hg : roots g = 1) (U : Config (n*3)) (m : ℝ) :
    augmented (majoranaMatrix (SeaRoots.gauge g U) m) (mean (SeaRoots.gauge g U)) =
      turn g (augmented (majoranaMatrix U m) (mean U)) := by
  rw [Schur.augmented,Schur.augmented,map_add,turn_majorana,based_mean hg,Matrix.transpose_mul,frame_transpose]
  congr 1
  change _ = frame g * _ * star (frame g)
  simp only [Matrix.mul_assoc]

theorem based_reduced (hg : roots g = 1) (U : Config (n*3)) (m : ℝ) :
    reduced (majoranaMatrix (SeaRoots.gauge g U) m) (mean (SeaRoots.gauge g U)) =
      reduced (majoranaMatrix U m) (mean U) := by
  unfold Schur.reduced Schur.response
  rw [based_augmented hg,inverse_frame,based_mean hg,Matrix.transpose_mul,frame_transpose]
  have he (A : Op (n*3)) : turn g A = frame g * A * star (frame g) := rfl
  simp only [he,Matrix.mul_assoc]
  simp only [← Matrix.mul_assoc (star (frame g)) (frame g),cancel_left,Matrix.one_mul]

end XuGap.Su2Construction.Exchange
end

/-! Gauge fixing preserves the exact ordered lifted Pfaffian and each entry of the conditional matrix. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]


open XuGap.Su2Construction.Block XuGap.Su2Construction.Schur XuGap.Su2Construction.Quartic
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open SeaRoots OriginalMeasure OriginalMeasure.Occupied WardGram
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
open scoped Classical Matrix Matrix.L2OpNorm ComplexConjugate
attribute [local instance] slot_nonzero
variable {n : ℕ}

variable [NeZero n] {g : Frames (n*3)}

theorem based_response (hg : roots g = 1) (U : Config (n*3)) (β m : ℝ) :
    responseMatrix β m (SeaRoots.gauge g U) = responseMatrix β m U := by
  simp only [responseMatrix,invariant_density,based_reduced hg]

theorem based_density (he : Even n) (hg : roots g = 1) (U : Config (n*3)) (β m : ℝ) :
    density β m (SeaRoots.gauge g U) = density β m U := by
  have hn := NeZero.pos n
  let d : Geometry := ⟨n*3,by omega,he.mul_right 3⟩
  have h := turn_pf g (Schur.augmented (majoranaMatrix U m) (mean U))
  rw [← based_augmented hg,ordered_orientation d g,one_mul,augmented_physical,augmented_physical] at h
  unfold density Scalar.pf
  rw [h,invariant_density]

/-- Original reference field with the tree links fixed before solving
the coarse products. The nonforest fields are still fundamental SU(2). -/
def slice (V : Config n) (y : Remaining n → SU2) := rebuild V (attach y)

omit [NeZero n] in
theorem slice_continuous (V : Config n) : Continuous (slice V) :=
  (rebuild_continuous n).comp ((attach_continuous n).prodMk (continuous_const (y:=V)))

theorem slice_law (he : Even n) (β m : ℝ) (V : Config n) (w : Block.Fiber n) :
    density β m (slice V (flatten V w)) = density β m (rebuild V w) ∧
    responseMatrix β m (slice V (flatten V w)) = responseMatrix β m (rebuild V w) := by
  rw [slice,flattened]
  exact ⟨based_density he (based _) _ _ _,based_response (based _) _ _ _⟩

theorem fixed_integral {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (he : Even n) (β m : ℝ) (V : Config n)
    (f : ℝ → Op n → Z)
    (hm : AEStronglyMeasurable (fun y => f (density β m (slice V y))
      (responseMatrix β m (slice V y))) (productHaar (Remaining n))) :
    (∫ w, f (density β m (rebuild V w)) (responseMatrix β m (rebuild V w)) ∂fiberHaar n) =
    ∫ y, f (density β m (slice V y)) (responseMatrix β m (slice V y)) ∂productHaar (Remaining n) := by
  rw [← (fixed_measure V).map_eq] at hm ⊢
  rw [integral_map (fixed_measure V).measurable.aemeasurable hm]
  apply integral_congr_ae
  exact Eventually.of_forall fun w => by
    dsimp only
    rw [(slice_law he β m V w).1,(slice_law he β m V w).2]

end XuGap.Su2Construction.Exchange
end
