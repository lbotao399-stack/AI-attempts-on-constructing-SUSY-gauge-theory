import GroupedPaths.Expansions

/-! A single complete path family realizes the unique inverse into the projected source at every field. Only the two grouped defects need small norm. -/
namespace XuGap.GroupedPaths
noncomputable section
open scoped BigOperators
open scoped Matrix
variable {Ω I J : Type} {α : ℝ} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

variable {P : Ω → Matrix I I ℂ} {A : Ω → Matrix J I ℂ} {D : Ω → Matrix I J ℂ}
    {d q : ℝ} (ha : 0 ≤ α)

structure Resolves (P : Ω → Matrix I I ℂ) (A : Ω → Matrix J I ℂ)
    (C : Ω → Matrix I J ℂ) : Prop where
  ran : ∀ x, P x * C x = C x
  left : ∀ x, C x * A x = P x
  right : ∀ x, A x * C x = 1

omit [DecidableEq I] in
theorem Resolves.unique {C C' : Ω → Matrix I J ℂ} (h : Resolves P A C) (k : Resolves P A C') :
    C = C' := by
  funext x
  rw [← k.ran, ← h.left, Matrix.mul_assoc, k.right, Matrix.mul_one]

include ha in
theorem chart_inverse (hP : ∀ x, P x * P x = P x) (hA : ∀ x, A x * P x = A x)
    (hd : 0 ≤ d) (hq : 0 ≤ q) (lt : q < 1)
    (seed : Admits α (fun x => P x * D x) d)
    (r : Admits α (fun x => 1 - A x * D x) q)
    (l : Admits α (fun x => P x - D x * A x) q) :
    ∃ C, Resolves P A C ∧ Admits α C (d/(1-q)) := by
  obtain ⟨W,hW,w⟩ := seed
  obtain ⟨E,hE,e⟩ := r
  obtain ⟨F,hF,f⟩ := l
  dsimp only at e f
  let C := W.mul (E.remainder hq lt hE 0)
  have hc : C.both (d/(1-q)) := by
    have b := Paths.mul_both hd (div_nonneg (pow_nonneg hq 0) (sub_pos.mpr lt).le) hW
      (E.remainder_both hq lt hE 0)
    simpa only [C, pow_zero, mul_one_div] using b
  have cr (x : Ω) : C.read x = P x * D x * (E.remainder hq lt hE 0).read x := by
    rw [show C = W.mul (E.remainder hq lt hE 0) from rfl, Paths.mul_read _ _ ha, w]
  have k (x : Ω) : P x * C.read x = C.read x ∧ A x * C.read x = 1 := by
    rw [cr]
    apply projected_resolves _ _ _ (hP x) (hA x)
    rw [← e x]
    exact E.neumann_right hq lt hE ha x
  refine ⟨C.read, ⟨fun x => (k x).1, fun x => ?_, fun x => (k x).2⟩,
    C, hc, fun _ => rfl⟩
  apply projected_left _ _ (D x) _ (hP x) (hA x) (k x).1 (k x).2 ((F.remainder hq lt hF 0).read x)
  rw [← f x]
  exact F.neumann_left hq lt hF ha x

omit [DecidableEq I] in
theorem Resolves.apply_error {C : Ω → Matrix I J ℂ} (h : Resolves P A C)
    {K : Type} (U : Ω → Matrix J K ℂ) (W : Ω → Matrix I K ℂ) (x : Ω) :
    C x * U x - W x = (P x * W x - W x) + C x * (U x - A x * W x) :=
  projected_correction _ _ _ _ _ (h.left x)

end
end XuGap.GroupedPaths
#print axioms XuGap.GroupedPaths.Resolves
#print axioms XuGap.GroupedPaths.Resolves.unique
#print axioms XuGap.GroupedPaths.chart_inverse
#print axioms XuGap.GroupedPaths.Resolves.apply_error
