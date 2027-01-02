import WickJets.Evaluate
import WickJets.Flags

/-! Retaining less length decay does not change any signed amplitude. Increasing the common derivative allowance changes only the proof of its bound. -/
namespace XuGap.WickJets
noncomputable section
open scoped BigOperators

open GroupedPaths
variable {Ω I Y : Type} [MeasurableSpace Ω]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E} {K : ℕ} {D α β : ℝ}
variable {J L : Type} {A B : Paths Ω α I J} {C : Paths Ω α J L}
variable {B₀ ε : ℝ} (T : Walks A K u D)
    (h : β ≤ α) (hε : 0 < ε) (gap : (K:ℝ)*ε ≤ α-β) (hd : 0 ≤ D)
    (loss : D*(1+ε⁻¹) ≤ B₀)

def Walks.allow : family (reduce A h) K u B₀ := fun i j => {
  value := (T i j).value
  original := (T i j).original
  measured := (T i j).measured
  bound := fun z t a => by
    have g : ((1*K:ℕ):ℝ)*ε ≤ α-β := by simpa using gap
    have b := (Marked.vary h hε g hd ((T i j).mark hd)).bound z t a
    exact b.enlarge (by positivity) (by simpa only [pow_one] using loss) ((lower (A.get i j) h).nn t) le_rfl
}

theorem Walks.coherent (a : E) :
    varying (reduce A h) (T.allow h hε gap hd loss) a = reduce (T.evaluate a) h := rfl

variable {c : Ω → I → ℂ} {w : I → ℝ} (F : Coefficients c K u D w)

def Coefficients.allow (le : D ≤ B₀) : Coefficients c K u B₀ w where
  value := F.value
  original := F.original
  measured := F.measured
  bound z i a := (F.bound z i a).enlarge hd le ((norm_nonneg _).trans (F.bound z i a).value) le_rfl

end
end XuGap.WickJets
#print axioms XuGap.WickJets.Walks.allow
#print axioms XuGap.WickJets.Walks.coherent
#print axioms XuGap.WickJets.Coefficients.allow
