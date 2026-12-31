import WickJets.Coefficients

/-! The indicator and the incoming hard reading are evaluated at the held fine field. Positive coarse derivatives act only on the soft factors. -/
namespace XuGap.WickJets
noncomputable section
open scoped BigOperators

open GroupedPaths
variable {Ω I Y : Type} [MeasurableSpace Ω]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E} {K : ℕ} {D α β : ℝ}
variable (K : ℕ) (u : E) (hd : 0 ≤ D) (c : Ω → I → ℂ) (w : I → ℝ)
    (mc : ∀ i, Measurable (fun z => c z i)) (hc : ∀ z i, ‖c z i‖ ≤ w i)

def freeze : Coefficients c K u D w where
  value z i _ := c z i
  original _ _ := rfl
  measured i _ := mc i
  bound z i a := (constant K a (c z i)).enlarge le_rfl hd (norm_nonneg _) (hc z i)

theorem freeze_pos (z : Ω) (i : I) (a : E) {k : ℕ} (hk : 0 < k) :
    iteratedFDeriv ℝ k ((freeze K u hd c w mc hc).value z i) a = 0 :=
  by simp only [freeze,iteratedFDeriv_const_of_ne hk.ne',Pi.zero_apply]

variable {c w}
def heldTest (F : Coefficients c K u D w) (s : I → Set Ω)
    (hs : ∀ i, MeasurableSet (s i)) (hw : ∀ i, 0 ≤ w i) :
    Coefficients (fun z i => (s i).indicator (fun t => c t i) z) K u D w where
  value z i a := (s i).indicator (fun t => F.value t i a) z
  original z i := by simp only [F.original]
  measured i a := (F.measured i a).indicator (hs i)
  bound z i a := by
    by_cases h : z ∈ s i
    · simp only [Set.indicator_of_mem h]
      exact F.bound z i a
    simp only [Set.indicator_of_notMem h]
    exact (constant K a (0:ℂ)).enlarge le_rfl hd (norm_nonneg _) (by simpa using hw i)

end
end XuGap.WickJets
#print axioms XuGap.WickJets.freeze
#print axioms XuGap.WickJets.freeze_pos
#print axioms XuGap.WickJets.heldTest
