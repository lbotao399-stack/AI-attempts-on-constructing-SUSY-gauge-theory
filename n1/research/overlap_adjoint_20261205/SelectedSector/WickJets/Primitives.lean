import WickJets.Walk

/-! Signs, complex phases and conjugation leave the unsigned path price unchanged up to the original coefficient norm. -/
namespace XuGap.WickJets
noncomputable section
open scoped BigOperators

open GroupedPaths
variable {Ω I Y : Type} [MeasurableSpace Ω]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E} {K : ℕ} {D α β : ℝ}
variable {A : Entry Ω α}

def Walk.fixed (A : Entry Ω α) (h : ∀ p, Measurable (fun z => A.value z p))
    (hd : 0 ≤ D) : Walk A K u D where
  value z p _ := A.value z p
  original _ _ := rfl
  measured p _ := h p
  bound z p a := (constant K a (A.value z p)).enlarge le_rfl (mul_nonneg hd (A.len p))
    (norm_nonneg _) (A.controls _ _)

def Walk.scalar (c : ℂ) : Walk (Entry.constant Ω α c) K u D where
  value _ _ _ := c
  original _ _ := rfl
  measured _ _ := measurable_const
  bound _ _ a := by simpa only [Entry.constant,mul_zero] using constant K a c

def Walk.empty : Walk (Entry.empty Ω α) K u D where
  value _ := Empty.elim
  original _ t := nomatch t
  measured t := nomatch t
  bound _ t := nomatch t

def Walk.conjugate (V : Walk A K u D) : Walk A.conjugate K u D where
  value z p a := star (V.value z p a)
  original z p := by rw [V.original]; rfl
  measured p a := Complex.conjLIE.continuous.measurable.comp (V.measured p a)
  bound z p a := (V.bound z p a).isometry Complex.conjLIE

end
end XuGap.WickJets
#print axioms XuGap.WickJets.Walk.fixed
#print axioms XuGap.WickJets.Walk.scalar
#print axioms XuGap.WickJets.Walk.empty
#print axioms XuGap.WickJets.Walk.conjugate
