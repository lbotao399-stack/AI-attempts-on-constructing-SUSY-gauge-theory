import WickJets.Marked

/-! A rate proportional to the number of traversed steps is stable under arbitrary concatenations. Zero-length constant factors are free. -/
namespace XuGap.WickJets
noncomputable section
open scoped BigOperators

open GroupedPaths
variable {Ω I Y : Type} [MeasurableSpace Ω]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E} {K : ℕ} {D α β : ℝ}

structure Walk (A : Entry Ω α) (K : ℕ) (u : E) (D : ℝ) where
  value : Ω → A.Path → E → ℂ
  original : ∀ z t, value z t u = A.value z t
  measured : ∀ t a, Measurable (fun z => value z t a)
  bound : ∀ z t a, priced K a (D*A.length t) (A.bound t) (value z t)

variable {A B : Entry Ω α} (V : Walk A K u D) (W : Walk B K u D)

def Walk.mark (hd : 0 ≤ D) : Marked A K u D 1 where
  value := V.value
  original := V.original
  measured := V.measured
  bound z t a := (V.bound z t a).enlarge (mul_nonneg hd (A.len _))
    (mul_le_mul_of_nonneg_left (by simp) hd) (A.nn _) le_rfl

def Walk.concat : Walk (A.concat B) K u D where
  value z p a := V.value z p.1 a * W.value z p.2 a
  original z p := by rw [V.original,W.original]; rfl
  measured p a := (V.measured _ _).mul (W.measured _ _)
  bound z p a := by
    have h := (V.bound z p.1 a).mul (W.bound z p.2 a)
    rw [← mul_add] at h
    exact h

def Walk.combine : Walk (A.combine B) K u D where
  value z := Sum.elim (V.value z) (W.value z)
  original z
    | .inl p => V.original z p
    | .inr p => W.original z p
  measured p a := by cases p with
    | inl q => exact V.measured q a
    | inr q => exact W.measured q a
  bound z p a := by cases p with
    | inl q => exact V.bound z q a
    | inr q => exact W.bound z q a

def Walk.collect {F : I → Entry Ω α} (T : ∀ i, Walk (F i) K u D)
    (h : Summable fun i => (F i).total) : Walk (Entry.collect F h) K u D where
  value z p := (T p.1).value z p.2
  original z p := (T p.1).original z p.2
  measured p a := (T p.1).measured p.2 a
  bound z p a := (T p.1).bound z p.2 a

end
end XuGap.WickJets
#print axioms XuGap.WickJets.Walk
#print axioms XuGap.WickJets.Walk.mark
#print axioms XuGap.WickJets.Walk.concat
#print axioms XuGap.WickJets.Walk.combine
#print axioms XuGap.WickJets.Walk.collect
