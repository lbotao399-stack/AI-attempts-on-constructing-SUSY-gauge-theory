import GroupedPaths.DirectDefects

/-! Compare the solution with the direct lift of the solved free column. The free cancellation occurs inside the numerical column. A bound on the product of two absolute path matrices is unnecessary for that leading term. -/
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

variable {K : Type} [Fintype K] {U U₀ : Ω → Matrix J K ℂ} {W : Ω → Matrix I K ℂ}
    (u : Admits α (fun x => U x - U₀ x) (4*δ*t^6))
    (w : Admits α W (t^5))
    (pw : Admits α (fun x => P₀ x * W x - W x) (δ*t^11))
    (aw : Admits α (fun x => U₀ x - A₀ x * W x) (δ*t^11))

include ht ha a u w aw in
omit [DecidableEq I] [DecidableEq J] in
theorem column_defect : Admits α (fun x => U x - A x * W x) (9*δ*t^11) := by
  have tp := ht.pos
  have dp := ht.nn
  have h := (u.add aw ha).sub (a.mul w ha (by positivity) (by positivity)) ha
  refine (h.mono ?_).congr (fun x => ?_)
  · linarith only [ht.mono (show 6 ≤ 11 by decide)]
  · simp only [Matrix.sub_mul]
    abel

variable {C : Ω → Matrix I J ℂ} (inv : Resolves P A C) (c : Admits α C (4*t^5))

include ht ha p a u w pw aw inv c in
omit [DecidableEq I] in
theorem solved_column : Admits α (fun x => C x * U x - W x) (38*δ*t^16) := by
  have tp := ht.pos
  have dp := ht.nn
  have z := column_defect ht ha a u w aw
  have h := (p.on_range ht ha w pw).add (c.mul z ha (by positivity) (by positivity)) ha
  refine (h.mono ?_).congr (fun x => (inv.apply_error U W x).symm)
  linarith only [ht.mono (show 11 ≤ 16 by decide)]

include ht ha in
omit [DecidableEq I] [DecidableEq J] in
theorem column_total {V : Ω → Matrix I K ℂ}
    (lead : Admits α W (t^5)) (err : Admits α (fun x => V x - W x) (38*δ*t^16)) :
    Admits α V (2*t^5) := by
  refine ((err.add lead ha).mono ?_).congr (fun x => sub_add_cancel _ _)
  linarith only [ht.bound (show 16 ≤ 18 by decide), one_le_pow₀ ht.one (n := 5)]

include ht ha in
omit [DecidableEq J] in
theorem dressed_column {V : Ω → Matrix I K ℂ} {B : Ω → Matrix I I ℂ}
    (lead : Admits α W (t^5)) (err : Admits α (fun x => V x - W x) (38*δ*t^16))
    (graph : Admits α (fun x => B x - 1) δ) :
    Admits α (fun x => B x * V x - W x) (40*δ*t^16) := by
  have tp := ht.pos
  have h := (graph.mul (column_total ht ha lead err) ha ht.nn (by positivity)).add err ha
  refine (h.mono ?_).congr (fun x => ?_)
  · linarith only [ht.mono (show 5 ≤ 16 by decide)]
  · simp only [Matrix.sub_mul, Matrix.one_mul]
    abel

end
end XuGap.GroupedPaths
#print axioms XuGap.GroupedPaths.column_defect
#print axioms XuGap.GroupedPaths.solved_column
#print axioms XuGap.GroupedPaths.column_total
#print axioms XuGap.GroupedPaths.dressed_column
