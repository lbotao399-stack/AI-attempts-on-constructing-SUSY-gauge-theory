import ChargeLimit.DampRange

/-! The gradient at one fine component reads only the radius-one cube, for all periods. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Chart

open Haar (Edge)
open Force (Face visits faces)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β δ r : ℝ}

variable {p : Face N} {i j : Index N} {X Y : Field N}

lemma step_site (p : Face N) (d a : Fin 4) :
    (p.1 + unitStep d : Paper.Lattice (N*2)) a = p.1 a ∨ (p.1 + unitStep d : Paper.Lattice (N*2)) a = p.1 a + 1 := by
  by_cases h : a = d
  · subst a; simp [unitStep]
  left
  rw [Pi.add_apply,unitStep,Pi.single_eq_of_ne h,add_zero]

lemma site {e : Edge (N*2)} (h : visits p e) (a : Fin 4) :
    e.1 a = p.1 a ∨ e.1 a = p.1 a + 1 := by
  rcases h with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact step_site p p.2.1 a
  · exact Or.inl rfl
  exact step_site p p.2.2 a

lemma offset {e : Edge (N*2)} (h : visits p e) :
    ∃ z : Fin 4 → ℤ, (∀ a, 0 ≤ z a ∧ z a ≤ 1) ∧ ∀ a, e.1 a = p.1 a + z a := by
  refine ⟨fun a => if e.1 a = p.1 a then 0 else 1,fun a => by dsimp only; split <;> simp,fun a => ?_⟩
  dsimp only
  split
  · next he => rw [Int.cast_zero,add_zero,he]
  next he =>
    rw [Int.cast_one]
    exact (site h a).resolve_left he

lemma together (h : visits p i.1) (k : visits p j.1) : Near 1 i j := by
  obtain ⟨z,hz,e⟩ := offset h
  obtain ⟨w,hw,f⟩ := offset k
  refine ⟨w-z,fun a => by rw [Pi.sub_apply]; have := hz a; have := hw a; omega,fun a => ?_⟩
  rw [Pi.sub_apply,Int.cast_sub,e a,f a]
  abel

lemma depend (h : visits p i.1) (he : ∀ j, Near 1 i j → X j = Y j) :
    window p s X = window p s Y :=
  Prod.ext rfl (funext fun d => funext fun a => he (slot p d,a) (together h (hit p d)))

lemma local_derivative (hx : Ready c s X) (hy : Ready c s Y)
    (he : ∀ j, Near 1 i j → X j = Y j) :
    fderiv ℝ (action c s) X (unit i) = fderiv ℝ (action c s) Y (unit i) := by
  rw [hx.first,hy.first]
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : visits p i.1
  · rw [depend h he]
  rw [outside p h,map_zero,map_zero]

lemma local_gradient (hx : Ready c s X) (hy : Ready c s Y)
    (he : ∀ j, Near 1 i j → X j = Y j) : grad c s X i = grad c s Y i := by
  rw [grad,grad,mask_apply,mask_apply,coords,coords,local_derivative hx hy he]

end ChargeLimit.Chart
