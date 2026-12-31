import CompactTest
import StressClaim
import SupplyFactors
import TradeCharge

/-!
# An arbitrary test satisfying the original charge profile
-/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace

open Complex Matrix

open GoT GoT.Theory

namespace LocalStress

variable {T : Theory}

theorem both_actions (w : Ward T) {h f : Test} {ρ τ r : ℝ} (d : InDiamond ρ h)
    (m : 2*ρ + τ < r) (uf : ChargeProfile τ r f) (α : Fin 2) :
    Acts T (T.field (T.J 0 α) f) (T.δ α) h ∧ Acts T (T.field (T.Jb 0 α) f) (T.δb α) h := by
  by_cases z : h = 0
  · subst h;constructor <;> intro V <;> simp
  obtain ⟨cf,η,χ,e,sl,n,b⟩ := uf
  have u := regular_space cf e n
  have t := time_smooth e b
  have cc : HasCompactSupport η :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) sl
  have law := w ρ τ r (radius_pos d z) (time_positive sl n) m η χ f t u.1 cc u.2 sl n b e
  exact ⟨fun V => (law V h (compact_test d) d α).1,fun V => (law V h (compact_test d) d α).2⟩

end LocalStress
