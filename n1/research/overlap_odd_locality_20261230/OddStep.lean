import OddMove

/-!
# Induction through any compactly smeared field
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory LocalStress
namespace OddLocal
variable {T : Theory}

open CurrentBalance Set GoT.Deriv Filter

theorem step (s : Seed T) (d : Data T) (v : T.U.smooth) (m : Small T v)
    (W : T.L) (g : Test) (cg : HasCompactSupport g) :
    Small T (T.field W g v) := by
  intro V pV f cf u du U hU k ε e
  let A := U ∩ {z | ∀ x ∈ tsupport f, ∀ y ∈ tsupport g, Cone u (z + (x-y))}
  have ha : Beyond u A := fun y => (hU y).and (far_support du f g cf cg y)
  have hf : ∀ z ∈ A, Faces u (tr z f) g := by
    intro z hz x hx y hy
    have a := hz.2 _ (translate_support f x z hx) y hy
    rwa [show z+(x-z-y) = x-y by abel] at a
  obtain ⟨N,l⟩ := d.field_bound (T.par W)
  obtain ⟨C,S,b⟩ := l k
  let B := C * S.sup (schwartzSeminormFamily ℂ E4 ℂ) g
  obtain ⟨a,ha',z⟩ := m V pV f cf u du A ha (k+N) (ε / (|B|+1)) (by positivity)
  have incl : mix f A ⊆ mix f U :=
    convexHull_mono (image_mono (show A ⊆ U from inter_subset_left))
  refine ⟨a,incl ha',?_⟩
  rw [commute_avg s d v m V W pV f g cf cg du A hf a ha']
  apply (b g _).trans_lt
  have q : B ≤ |B| + 1 := by linarith [le_abs_self B]
  exact (mul_le_mul_of_nonneg_right q (norm_nonneg _)).trans_lt
    ((lt_div_iff₀' (by positivity : 0 < |B|+1)).mp z)

theorem word (s : Seed T) (d : Data T) (ht : VacuumBalance.Invariant T)
    (hu : VacuumBalance.UniqueLine T) (l : List (T.L × Test))
    (c : ∀ a ∈ l, HasCompactSupport a.2) :
    Small T ((l.map fun a => T.field a.1 a.2).prod T.Ω) := by
  induction l with
  | nil => exact initial s d ht hu
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply]
    exact step s d _ (ih (fun b i => c b (List.mem_cons_of_mem _ i))) _ _
      (c a (List.mem_cons_self ..))

#print axioms OddLocal.step
#print axioms OddLocal.word
end OddLocal
