import GroupedPaths.LiftProduct

/-! The lifted rectangular free inverse is used once per grouped product. The error estimates use a single power of the curvature, including the two differently ordered defects. -/
namespace XuGap.GroupedPaths
noncomputable section
open scoped BigOperators
open scoped Matrix
variable {Ω I J : Type} {α : ℝ} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

variable {t δ : ℝ} (ht : SmallChart t δ) (ha : 0 ≤ α)
    {P P₀ : Ω → Matrix I I ℂ} {A A₀ : Ω → Matrix J I ℂ} {D : Ω → Matrix I J ℂ}
    (p : LiftBounds α t δ P P₀)
    (a : Admits α (fun x => A x - A₀ x) (4*δ*t^6))
    (d : Admits α D (t^5))

include ht ha p d in
omit [DecidableEq I] [DecidableEq J] in
theorem seed_cap
    (pd : Admits α (fun x => P₀ x * D x - D x) (δ*t^11)) :
    Admits α (fun x => P x * D x) (2*t^5) := by
  have h := (p.on_range ht ha d pd).add d ha
  refine (h.mono ?_).congr (fun x => sub_add_cancel _ _)
  linarith only [ht.bound (show 11 ≤ 18 by decide), one_le_pow₀ ht.one (n := 5)]

include ht ha a d in
omit [DecidableEq I] in
theorem right_defect
    (ad : Admits α (fun x => 1 - A₀ x * D x) (δ*t^11)) :
    Admits α (fun x => 1 - A x * D x) (6*δ*t^11) := by
  have tp := ht.pos
  have dp := ht.nn
  have h := ad.sub (a.mul d ha (by positivity) (by positivity)) ha
  refine (h.mono ?_).congr (fun x => ?_)
  · linarith only [show 0 ≤ δ*t^11 by positivity]
  · simp only [Matrix.sub_mul]
    abel

include ht ha p a d in
omit [DecidableEq I] [DecidableEq J] in
theorem left_defect
    (da : Admits α (fun x => P₀ x - D x * A₀ x) (δ*t^11)) :
    Admits α (fun x => P x - D x * A x) (6*δ*t^11) := by
  have tp := ht.pos
  have dp := ht.nn
  have h := (p.error.add da ha).sub (d.mul a ha (by positivity) (by positivity)) ha
  refine (h.mono ?_).congr (fun x => ?_)
  · linarith only [ht.mono (show 4 ≤ 11 by decide)]
  · simp only [Matrix.mul_sub]
    abel

include ht ha p a d in
theorem lifted_inverse
    (hP : ∀ x, P x * P x = P x) (hA : ∀ x, A x * P x = A x)
    (pd : Admits α (fun x => P₀ x * D x - D x) (δ*t^11))
    (ad : Admits α (fun x => 1 - A₀ x * D x) (δ*t^11))
    (da : Admits α (fun x => P₀ x - D x * A₀ x) (δ*t^11)) :
    ∃ C, Resolves P A C ∧ Admits α C (4*t^5) := by
  have tp := ht.pos
  have dp := ht.nn
  obtain ⟨C, eq, price⟩ := chart_inverse ha hP hA (by positivity : 0 ≤ 2*t^5)
    (by positivity : 0 ≤ 6*δ*t^11) (by linarith only [ht.defect])
    (seed_cap ht ha p d pd) (right_defect ht ha a d ad) (left_defect ht ha p a d da)
  exact ⟨C, eq, price.mono ht.inverse_cap⟩

end
end XuGap.GroupedPaths
#print axioms XuGap.GroupedPaths.seed_cap
#print axioms XuGap.GroupedPaths.right_defect
#print axioms XuGap.GroupedPaths.left_defect
#print axioms XuGap.GroupedPaths.lifted_inverse
