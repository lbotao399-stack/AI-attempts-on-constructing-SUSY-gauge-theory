import ResidualLaw.SeaHistoryRead

/-! Sum on the equivalence classes of assignments without choosing
representatives. Each assignment carries the inverse of its exact
class size. Empty output cells contribute zero. -/
noncomputable section
open Finset MeasureTheory
open scoped Matrix BigOperators
namespace XuGap
open OriginalMeasure OriginalMeasure.Occupied ActualFiniteSU2OverlapU01
set_option maxHeartbeats 3600000
set_option maxRecDepth 5900
variable (r : ActualU1FiniteRegulator) {m : ℝ} (hm : 0 < m) (hm1 : m ≤ 1)

variable {α β τ : Type*} [DecidableEq τ]
  (P : Finset α) (S : Finset β) (c : α → β → τ)

def sea_multiplicity (b : τ) : ℝ :=
  ∑ p ∈ P, ∑ f ∈ S, if c p f = b then (1:ℝ) else 0

theorem sea_class_pos (p : α) (hp : p ∈ P) (f : β) (hf : f ∈ S) :
    0 < sea_multiplicity P S c (c p f) := by
  refine sum_pos' (fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num) ?_
  exact ⟨p,hp,sum_pos' (fun _ _ => by split <;> norm_num) ⟨f,hf,by simp⟩⟩

theorem sea_class_sum (t : Finset τ) (F : τ → ℝ)
    (cover : ∀ p ∈ P, ∀ f ∈ S, c p f ∈ t)
    (empty : ∀ b, (∀ p ∈ P, ∀ f ∈ S, c p f ≠ b) → F b = 0) :
    (∑ b ∈ t, F b) =
      ∑ p ∈ P, ∑ f ∈ S, F (c p f) / sea_multiplicity P S c (c p f) := by
  classical
  have e (b : τ) : F b = ∑ p ∈ P, ∑ f ∈ S,
      if c p f = b then F b / sea_multiplicity P S c b else 0 := by
    by_cases h : ∀ p ∈ P, ∀ f ∈ S, c p f ≠ b
    · simp [empty b h]
    push_neg at h
    obtain ⟨p,hp,f,hf,rfl⟩ := h
    have h0 := (sea_class_pos P S c p hp f hf).ne'
    let q := F (c p f) / sea_multiplicity P S c (c p f)
    calc
      _ = q * sea_multiplicity P S c (c p f) := (div_mul_cancel₀ _ h0).symm
      _ = _ := by
        change q * (∑ i ∈ P, ∑ j ∈ S, if c i j = c p f then (1:ℝ) else 0) =
          ∑ i ∈ P, ∑ j ∈ S, if c i j = c p f then q else 0
        simp only [mul_sum,mul_ite,mul_one,mul_zero]
  calc
    _ = ∑ b ∈ t, ∑ p ∈ P, ∑ f ∈ S,
        if c p f = b then F b / sea_multiplicity P S c b else 0 :=
      sum_congr rfl fun b _ => e b
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun p hp => ?_
      rw [sum_comm]
      refine sum_congr rfl fun f hf => ?_
      simp [cover p hp f hf]

#print axioms XuGap.sea_multiplicity
#print axioms XuGap.sea_class_pos
#print axioms XuGap.sea_class_sum
end XuGap
