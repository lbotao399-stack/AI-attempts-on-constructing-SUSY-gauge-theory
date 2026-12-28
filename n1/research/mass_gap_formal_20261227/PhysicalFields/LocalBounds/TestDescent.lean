import LocalBounds.LineLift
import LocalBounds.LineOrbit

/-!
# Construct the physical separated site from compact-test identities

Use the same four labels at each translate and every dyadic scale.
Only the common central scalar is restored when passing from the
centered compact identities to the uncentered SeparatedSite.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose
open Continuum
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}
    {g : Generators m} {S Λ : Type*} [AddCommGroup S] [Module ℝ S] {t : Tests S}
    {F : PointFamily m Λ} {q : Charges g F.grade} {ℓ : Fin 4 → Λ}
    {z : UniformGradient.Z} {w : Momentum} {v : ℂ}
local notation "OpH" => H →L[ℂ] H

section
variable {R : Type*} [Ring R] [Algebra ℂ R]

def Compose.siteRelations (Q P T : R) (U : Fin 4 → R) : Prop :=
  rotatedAction Q false (U 0) = 0 ∧
  rotatedAction Q true (U 1) = translationAction P (U 0) ∧
  rotatedAction Q true (U 2) = translationAction T (U 0) ∧
  translationAction T (U 1) = translationAction P (U 2) + rotatedAction Q false (U 3)

theorem Compose.center_relations {Q P T : R} {U W : Fin 4 → R}
    (h : siteRelations Q P T U) (a : ℂ) (h₀ : W 0 = U 0 - a • 1)
    (h₁ : W 1 = U 1) (h₂ : W 2 = U 2) (h₃ : W 3 = U 3) :
    siteRelations Q P T W := by
  unfold siteRelations
  rw [h₀,h₁,h₂,h₃]
  simp only [map_sub,map_smul,rotatedAction_one,translationAction_one,smul_zero,sub_zero]
  exact h

end

omit [CompleteSpace H] in
theorem Compose.line_relations {Q P T : Ops D} {U : t.compact → Fin 4 → Ops D}
    {W : Spacetime → TimeTest → Fin 4 → Ops D}
    (h : ∀ i, lineLift t (fun a => U a i) (fun x f => W x f i))
    (k : ∀ a, siteRelations Q P T (U a)) (x : Spacetime) (f : TimeTest) :
    siteRelations Q P T (W x f) :=
  ⟨lift_zero (lift_rotated (h 0) Q false) (fun a => (k a).1) x f,
    lift_eq (lift_rotated (h 1) Q true) (lift_translation (h 0) P) (fun a => (k a).2.1) x f,
    lift_eq (lift_rotated (h 2) Q true) (lift_translation (h 0) T) (fun a => (k a).2.2.1) x f,
    lift_eq (lift_translation (h 1) T)
      (lift_add (lift_translation (h 2) P) (lift_rotated (h 3) Q false))
      (fun a => (k a).2.2.2) x f⟩

def Compose.testRelations (t : Tests S) (F : PointFamily m Λ) (q : Charges g F.grade)
    (ℓ : Fin 4 → Λ) (z : UniformGradient.Z) (w : Momentum) : Prop :=
  ∀ h : t.compact, siteRelations (dottedField q z) (generatorField g (UniformGradient.direction z))
    (generatorField g (coordinates w)) (fun i => F.read g q.positive t (ℓ i) h)

theorem Compose.read_relations (h : testRelations t F q ℓ z w) (j : ℕ) (x : Spacetime) :
    siteRelations (dottedField q z) (generatorField g (UniformGradient.direction z))
      (generatorField g (coordinates w)) (fun i => siteRead g q.positive (F.point (ℓ i)) j x) :=
  line_relations (U := fun a i => F.read g q.positive t (ℓ i) a)
    (W := fun y f i => lineOperator g q.positive (F.point (ℓ i)) f y)
    (fun i => lift_point g q.positive t F (ℓ i)) h x (siteTest j)

def Compose.testSite (h : testRelations t F q ℓ z w) (v : ℂ) (j : ℕ) (r : ℝ) :
    physicalSite q z w :=
  let U (i : Fin 4) := siteRead g q.positive (F.point (ℓ i)) j (coordinates (r • w))
  let a : siteRelations (dottedField q z) (generatorField g (UniformGradient.direction z))
      (generatorField g (coordinates w)) U := read_relations h j _
  { s := U 0 + v • 1
    a := U 1
    e := U 2
    b := U 3
    qs := by rw [map_add,map_smul,rotatedAction_one,smul_zero,add_zero]; exact a.1
    qa := by rw [map_add,map_smul,translationAction_one,smul_zero,add_zero]; exact a.2.1
    qe := by rw [map_add,map_smul,translationAction_one,smul_zero,add_zero]; exact a.2.2.1
    curl := a.2.2.2 }

theorem Compose.test_components (h : testRelations t F q ℓ z w) (v : ℂ) :
    siteComponents F ℓ v (testSite h v) :=
  fun _ _ => ⟨add_sub_cancel_right _ _,rfl,rfl,rfl⟩

theorem Compose.test_motion (loc : F.Local g q.positive t) (h : testRelations t F q ℓ z w)
    (hw : w 0 = 0) (hu : ‖w‖ = 1) (v : ℂ) :
    (∀ j, weakSite (OpH) v (testSite h v j)) ∧
    timeSites s.pieces v (testSite h v) (testSite h v) :=
  ⟨component_weak g (test_components h v),time_sites F ℓ loc hw hu
    (test_components h v) (test_components h v)⟩

#print axioms XuGap.Compose.center_relations
#print axioms XuGap.Compose.line_relations
#print axioms XuGap.Compose.read_relations
#print axioms XuGap.Compose.test_components
#print axioms XuGap.Compose.test_motion
end XuGap
