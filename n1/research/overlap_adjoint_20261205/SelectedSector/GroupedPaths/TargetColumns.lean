import GroupedPaths.TransferBlocks

/-! Both target columns solve the same projected transfer. Their leading terms are the direct lifts of the already solved free columns. -/
namespace XuGap.GroupedPaths
noncomputable section
open scoped BigOperators
open scoped Matrix
variable {Ω I J : Type} {α : ℝ} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

variable {K : Type} [Fintype K] {t δ : ℝ}

structure ColumnData (α t δ : ℝ) (P₀ : Ω → Matrix I I ℂ) (A₀ : Ω → Matrix J I ℂ)
    (U U₀ : Ω → Matrix J K ℂ) (W : Ω → Matrix I K ℂ) : Prop where
  actual : Admits α (fun x => U x - U₀ x) (δ*t^4)
  lift : Admits α W (t^5)
  rangeError : Admits α (fun x => P₀ x * W x - W x) (δ*t^11)
  solveError : Admits α (fun x => U₀ x - A₀ x * W x) (δ*t^11)

variable {P P₀ : Ω → Matrix I I ℂ} {A A₀ : Ω → Matrix J I ℂ}
    {U U₀ : Ω → Matrix J K ℂ} {W : Ω → Matrix I K ℂ}
    {C : Ω → Matrix I J ℂ}

omit [DecidableEq I] in
theorem ColumnData.solve (z : ColumnData α t δ P₀ A₀ U U₀ W)
    (ht : SmallChart t δ) (ha : 0 ≤ α) (p : LiftBounds α t δ P P₀)
    (a : Admits α (fun x => A x - A₀ x) (4*δ*t^6)) (inv : Resolves P A C)
    (c : Admits α C (4*t^5)) :
    Admits α (fun x => C x * U x - W x) (38*δ*t^16) := by
  have tp := ht.pos
  have dp := ht.nn
  have h : δ*t^4 ≤ 4*δ*t^6 := by
    linarith only [ht.mono (show 4 ≤ 6 by decide), show 0 ≤ δ*t^6 by positivity]
  exact solved_column ht ha p a (z.actual.mono h) z.lift z.rangeError z.solveError inv c

omit [DecidableEq I] [DecidableEq J] in
theorem column_split {F G : Type} [Fintype F] [Fintype G] {C : Ω → Matrix (F ⊕ G) J ℂ}
    {W : Ω → Matrix (F ⊕ G) K ℂ} {b : ℝ}
    (h : Admits α (fun x => C x * U x - W x) b) :
    Admits α (fun x => (C x).toRows₁ * U x - (W x).toRows₁) b ∧
    Admits α (fun x => (C x).toRows₂ * U x - (W x).toRows₂) b :=
  h.split

end
end XuGap.GroupedPaths
#print axioms XuGap.GroupedPaths.ColumnData
#print axioms XuGap.GroupedPaths.ColumnData.solve
#print axioms XuGap.GroupedPaths.column_split
