-- SPDX-License-Identifier: Apache-2.0
import YM.Trace.Center
import YM.Extraction.Limits

set_option autoImplicit false
noncomputable section

namespace OctoberRecovery
open YM YM.Lattice YM.Wilson YM.Table Filter MeasureTheory Set
open scoped Topology BigOperators

variable {G : YM.Gauge} {C : Family G} {o : Extraction.Order} {S : Table C.book}

/-- Every coefficient of the finite Wilson cylinder is read in its original frame. -/
theorem cutoff_frame_expansion (d N p : ℕ) (v : C.label d)
    (z : Site (C.side N p)) (U : Config G (C.side N p)) :
    let H := C.labels.level d
    let M := C.factory d N p
    let t := C.path.levels.clock.threshold N
    C.O N p v z U = ((C.S.a N : ℂ)^d)⁻¹ * ∑ j : H.Index,
      (((t⁻¹ ^ (H.grades j).2 : ℝ) : ℂ) * M.terminal.symm v j) *
        (C.localSection d).places (Pi.single j 1) z U := by
  intro H M t
  let c := H.scaled t⁻¹ (M.terminal.symm v)
  let L : C.label d →ₗ[ℂ] ℂ := (LinearMap.proj (expandAt z U)).comp
    (IsLinearMap.mk' _ (C.localSection d).eval_linear)
  change ((C.S.a N : ℂ)^d)⁻¹ * L c =
    ((C.S.a N : ℂ)^d)⁻¹ * ∑ j : H.Index, c j * L (Pi.single j 1)
  apply congrArg (fun x : ℂ => ((C.S.a N : ℂ)^d)⁻¹ * x)
  calc
    L c = L (∑ j : H.Index, c j • Pi.single j 1) := congrArg L (pi_eq_sum_univ' c)
    _ = _ := by simp only [map_sum, map_smul, smul_eq_mul]

/-- Lift the scalar subtraction with the physical unit insertion of this family. -/
def centered_stress_lift (F : Spec.Final C o S) : C.label 4 :=
  (∑ a : Axis, S.representative 4 (F.sector.energy a a)) -
    (Trace.meanExact F : ℂ) • C.refUnit 4

theorem centered_stress_project (F : Spec.Final C o S) :
    S.project 4 (centered_stress_lift F) = Trace.traceField F := by
  change S.project 4 (centered_stress_lift F) =
    (∑ a : Axis, F.sector.energy a a) - (Trace.meanExact F : ℂ) • S.project 4 (C.refUnit 4)
  simp only [centered_stress_lift, map_sub, map_sum, map_smul, Table.rep]

/-- Exactly the same selected-phase mean is subtracted at every admitted cutoff. -/
theorem cutoff_stress_centering (F : Spec.Final C o S) (N p : ℕ) (hN : C.ref 4 ≤ N)
    (z : Site (C.side N p)) (U : Config G (C.side N p)) :
    C.O N p (centered_stress_lift F) z U =
      (∑ a : Axis, C.O N p (S.representative 4 (F.sector.energy a a)) z U) -
        (Trace.meanExact F : ℂ) := by
  let L : C.label 4 →ₗ[ℂ] (Config G (C.side N p) → ℂ) :=
    IsLinearMap.mk' _ (C.linearO N p 4 z)
  change L (centered_stress_lift F) U = _
  rw [centered_stress_lift, map_sub, map_sum, map_smul]
  change (∑ a : Axis, C.O N p (S.representative 4 (F.sector.energy a a)) z) U -
      (Trace.meanExact F : ℂ) * C.O N p (C.refUnit 4) z U = _
  simp [C.constant F.room.cutoff 4 hN z]

/-- A literal Wilson lattice moment for the registered translation of B
converges to the unselected stress shell, with one common window on the test.
Each row uses the full mesh sequence at the fixed suitable period. -/
theorem registered_translation_shell_limit (F : Spec.Final C o S)
    (ordered : (Extraction.Order.mk .full o.per).Ordered C S)
    {n d : ℕ} (b : Axis) (B : S.Field d) (q : Fin n → S.Tag)
    (t : Test (n+1)) (χ : E4 → ℝ)
    (window : ∀ x ∈ tsupport (t : Points (n+1) → ℂ), Table.Window x χ) :
    let tags : Fin (n+1) → S.Tag := Fin.cons ⟨d+1,F.sector.derivatives.deriv d b B⟩ q
    let raw : Fin (n+1) → C.book.Token := fun i =>
      ⟨(tags i).1, S.representative (tags i).1 (tags i).2⟩
    (Extraction.Order.mk .full o.per).limits (fun p => Extraction.suitable C.S p t)
      (fun N p => Extraction.Order.smears C N p raw t)
      (t.applyTo (fun x => Table.shellGrad S F.sector.energy χ b x q B)) := by
  intro tags raw
  have eqn : t.applyTo (fun x => Table.shellGrad S F.sector.energy χ b x q B) =
      t.applyTo (fun x => S.read x raw) := by
    unfold Test.applyTo
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ tsupport (t : Points (n+1) → ℂ)
    · exact congrArg (fun v : ℂ => t x * v)
        (F.phase.transport.charges.translation (t.tsupport_subset hx) q (window x hx) b d B)
    · have zero : t x = 0 := by
        by_contra h
        exact hx (subset_closure h)
      simp only [zero, zero_mul]
  rw [eqn]
  exact ordered.reads (n+1) raw t

end OctoberRecovery

#print axioms OctoberRecovery.cutoff_frame_expansion
#print axioms OctoberRecovery.centered_stress_project
#print axioms OctoberRecovery.cutoff_stress_centering
#print axioms OctoberRecovery.registered_translation_shell_limit
