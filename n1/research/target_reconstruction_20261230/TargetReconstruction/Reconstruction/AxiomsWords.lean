import TargetReconstruction.Reconstruction.Nodes

/-! Change of Euclidean coordinates for test functions, words and their integrals. -/

namespace TargetReconstruction.Donor
open MeasureTheory Complex GoT LatticeDag.FieldNodes
open scoped SchwartzMap ComplexConjugate
noncomputable section

/-- The Euclidean coordinate change reverses time and preserves distances. -/
def pointEquiv : E4 ≃ₗᵢ[ℝ] Paper.Space where
  toFun := point
  invFun y := !₂[-y 3, -y 0, -y 1, -y 2]
  map_add' x y := by ext μ; fin_cases μ <;> simp [point, add_comm]
  map_smul' c x := by ext μ; fin_cases μ <;> simp [point]
  left_inv x := by ext μ; fin_cases μ <;> simp [point]
  right_inv y := by ext μ; fin_cases μ <;> simp [point]
  norm_map' x := by
    simp only [EuclideanSpace.norm_eq, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    congr 1
    simp [point, Fin.sum_univ_four]
    ring

/-- The new time is the negative of the old time. -/
theorem pointEquiv_time (x : E4) : pointEquiv x 3 = -x 0 := by
  change point x 3 = _
  simp [point]

/-- A forward translation in donor time moves the new time into the past. -/
theorem pointEquiv_move (x : E4) (t : ℝ) :
    pointEquiv (x + t • e0) = pointEquiv x - t • EuclideanSpace.single 3 1 := by
  have e : pointEquiv e0 = -EuclideanSpace.single 3 (1 : ℝ) := by
    change point e0 = _
    ext μ
    fin_cases μ <;> simp [point, e0]
  rw [map_add, map_smul, e, smul_neg, sub_eq_add_neg]

/-- Reflection at time zero commutes with the coordinate change. -/
theorem pointEquiv_flip (x : E4) :
    pointEquiv (LatticeDag.FieldNodes.flip x) = TargetReconstruction.flip (pointEquiv x) := by
  unfold LatticeDag.FieldNodes.flip TargetReconstruction.flip
  rw [pointEquiv_time, mul_neg, neg_smul, sub_neg_eq_add, sub_eq_add_neg, ← neg_smul,
    pointEquiv_move, neg_smul, sub_neg_eq_add]

/-- A donor test function in the new Euclidean coordinates uses the inverse isometry. -/
def pointTest : GoT.Test →L[ℂ] TargetReconstruction.Test :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ pointEquiv.symm.toContinuousLinearEquiv

/-- A transported test function agrees with its source at corresponding points. -/
theorem pointTest_apply (f : GoT.Test) (x : E4) : pointTest f (pointEquiv x) = f x := by
  change f (pointEquiv.symm (pointEquiv x)) = _
  rw [pointEquiv.symm_apply_apply]

/-- A transported test function has the corresponding closed support. -/
theorem pointTest_support (f : GoT.Test) (x : E4) :
    pointEquiv x ∈ tsupport (pointTest f) ↔ x ∈ tsupport f := by
  change pointEquiv x ∈ tsupport (f ∘ pointEquiv.symm.toHomeomorph) ↔ _
  rw [tsupport_comp_eq_preimage, Set.mem_preimage]
  change pointEquiv.symm (pointEquiv x) ∈ tsupport f ↔ _
  rw [pointEquiv.symm_apply_apply]

/-- Compact support is preserved in both directions. -/
theorem pointTest_compact (f : GoT.Test) : HasCompactSupport (pointTest f) ↔ HasCompactSupport f := by
  refine ⟨fun h => ?_, fun h => h.comp_homeomorph pointEquiv.symm.toHomeomorph⟩
  have e : pointTest f ∘ pointEquiv.toHomeomorph = ⇑f := funext (pointTest_apply f)
  exact e ▸ h.comp_homeomorph pointEquiv.toHomeomorph

/-- Each Schwartz seminorm is unchanged under the isometry. -/
theorem pointTest_seminorm (f : GoT.Test) (k n : ℕ) :
    SchwartzMap.seminorm ℂ k n (pointTest f) = SchwartzMap.seminorm ℂ k n f := by
  have eq (x : E4) :
      ‖pointEquiv x‖ ^ k * ‖iteratedFDeriv ℝ n (pointTest f) (pointEquiv x)‖ =
      ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖ := by
    change ‖pointEquiv x‖ ^ k * ‖iteratedFDeriv ℝ n (f ∘ pointEquiv.symm) (pointEquiv x)‖ = _
    rw [pointEquiv.norm_map, pointEquiv.symm.norm_iteratedFDeriv_comp_right,
      pointEquiv.symm_apply_apply]
  apply le_antisymm
  · refine SchwartzMap.seminorm_le_bound ℂ k n _ (by positivity) fun y => ?_
    obtain ⟨x, rfl⟩ := pointEquiv.surjective y
    rw [eq]
    exact SchwartzMap.le_seminorm ℂ k n f x
  · refine SchwartzMap.seminorm_le_bound ℂ k n _ (by positivity) fun x => ?_
    rw [← eq]
    exact SchwartzMap.le_seminorm ℂ k n _ _

/-- The finite supremum used in the energy estimate is preserved. -/
theorem pointTest_sup (f : GoT.Test) (s : Finset (ℕ × ℕ)) :
    s.sup (schwartzSeminormFamily ℂ Paper.Space ℂ) (pointTest f) =
    s.sup (schwartzSeminormFamily ℂ E4 ℂ) f := by
  simp only [Seminorm.finset_sup_apply, schwartzSeminormFamily, pointTest_seminorm]

variable {V : Type}

/-- Change the test function of each letter while keeping its label. -/
def pointWord (w : Wd V) : Word V := w.map fun e => (e.1, pointTest e.2)

/-- Time ordering is reversed by the Euclidean coordinate change. -/
theorem pointWord_ordered (w : Wd V) : Decreasing (pointWord w) ↔ Ordered w := by
  simp only [Decreasing, pointWord, Ordered, List.forall_mem_map, pointTest_compact, List.pairwise_map]
  apply and_congr_right
  intro _
  apply Iff.of_eq
  congr 1
  funext p q
  apply propext
  rw [pointEquiv.surjective.forall]
  apply forall_congr'
  intro x
  rw [pointTest_support]
  apply imp_congr_right
  intro _
  rw [pointEquiv.surjective.forall]
  simp only [pointTest_support, pointEquiv_time, neg_lt_neg_iff]

/-- Positive words are exactly those transported into the past. -/
theorem pointWord_positive (w : Wd V) : Past (pointWord w) ↔ Positive w := by
  rw [Past, pointWord_ordered, Positive]
  simp only [pointWord, List.forall_mem_map]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro p
  apply imp_congr_right
  intro _
  rw [pointEquiv.surjective.forall]
  simp only [pointTest_support, pointEquiv_time, neg_lt_zero]

/-- Moving a word forward in donor time transports it to an earlier word. -/
theorem pointWord_moved (t : ℝ) (w u : Wd V) :
    Earlier t (pointWord w) (pointWord u) ↔ Moved (t • e0) w u := by
  simp only [Earlier, pointWord, Moved, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  apply Iff.of_eq
  congr 1
  funext p q
  apply propext
  apply and_congr_right
  intro _
  rw [pointEquiv.surjective.forall]
  simp only [← pointEquiv_move, pointTest_apply]

/-- The change of variables distributes over concatenation. -/
theorem pointWord_append (w u : Wd V) : pointWord (w ++ u) = pointWord w ++ pointWord u :=
  List.map_append

variable [AddCommGroup V] [Module ℂ V]

/-- Reversing and reflecting a word commutes with its transport. -/
theorem pointWord_reflected (o : TargetReconstruction.Ops V) (w u : Wd V) :
    TargetReconstruction.Reflected o (pointWord w) (pointWord u) ↔
      LatticeDag.FieldNodes.Reflected (oldOps o) w u := by
  simp only [TargetReconstruction.Reflected, pointWord, LatticeDag.FieldNodes.Reflected,
    ← List.map_reverse, List.forall₂_map_left_iff, List.forall₂_map_right_iff, oldOps]
  apply Iff.of_eq
  congr 1
  funext p q
  apply propext
  apply and_congr_right
  intro _
  rw [pointEquiv.surjective.forall]
  simp only [← pointEquiv_flip, pointTest_apply]

/-- Reindex a word integral by any natural number equal to its length. -/
private theorem value_length (G : TargetReconstruction.Points V) (w : Word V) {k : ℕ}
    (e : k = w.length) : value G w =
    ∫ y : Fin k → Paper.Space, (∏ j, (w.get (Fin.cast e j)).2 (y j)) *
      G k y fun j => (w.get (Fin.cast e j)).1 := by
  subst k
  rfl

/-- The product change of variables takes a word integral to its donor value. -/
theorem pointWord_value (G : TargetReconstruction.Points V) (w : Wd V) :
    value G (pointWord w) = val (oldValue G) w := by
  let e : (Fin w.length → E4) ≃ᵐ (Fin w.length → Paper.Space) :=
    MeasurableEquiv.piCongrRight fun _ => pointEquiv.toHomeomorph.toMeasurableEquiv
  have pres : MeasurePreserving e :=
    volume_preserving_pi (ι := Fin w.length) (α' := fun _ => E4) (β' := fun _ => Paper.Space)
      (f := fun _ => pointEquiv) fun _ => pointEquiv.measurePreserving
  rw [value_length G _ (show w.length = (pointWord w).length by simp [pointWord]),
    ← pres.integral_comp']
  unfold val oldValue oldPoints
  apply integral_congr_ae
  filter_upwards with x
  have ex : e x = fun j => pointEquiv (x j) := rfl
  rw [ex, mul_comm]
  simp only [pointWord, List.get_eq_getElem, List.getElem_map, Fin.val_cast, pointTest_apply]
  rfl

/-- The sesquilinear forms coincide for the transported families. -/
theorem pointWord_form (G : TargetReconstruction.Points V) {n m : ℕ}
    (c : Fin n → ℂ) (d : Fin m → ℂ) (w : Fin n → Wd V) (u : Fin m → Wd V) :
    TargetReconstruction.form G c d (fun i => pointWord (w i)) (fun j => pointWord (u j)) =
    LatticeDag.FieldNodes.form (oldValue G) c d w u := by
  simp only [TargetReconstruction.form, LatticeDag.FieldNodes.form, ← pointWord_append,
    pointWord_value]

end
end TargetReconstruction.Donor
