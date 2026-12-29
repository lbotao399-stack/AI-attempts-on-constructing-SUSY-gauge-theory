import VisibleModes.VisibleSplit

/-! Collect the terms with at least one singleton by their first
removed label. No bound on the deterministic scalar is required. -/
noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Matrix Module Finset MeasureTheory Filter Topology
namespace XuGap
open ActualFiniteSU2OverlapU01 OriginalMeasure OriginalMeasure.Occupied
set_option maxHeartbeats 1200000
set_option maxRecDepth 4200

variable {d : ℕ}
local notation "Choices" => Fin d → Fin 3
local notation "Panel" => Matrix (Fin d → Fin 3) (Fin d → Fin 3) ℂ

def visible_subtractions (p q : Fin d → Fin 3 → ℂ) (G H : Panel) : Prop :=
  ∃ F K : Fin d → Panel,
    (∀ i u u', (∀ j, j ≠ i → u j = u' j) → ∀ t, F i u t = F i u' t) ∧
    (∀ i t t', (∀ j, j ≠ i → t j = t' j) → ∀ u, K i u t = K i u t') ∧
    ∀ u t, G u t = H u t + ∑ i, (p i (u i) * F i u t + q i (t i) * K i u t)

theorem visible_subtract (v p q : Fin d → Fin 3 → ℂ)
    (hv : ∀ i, p i ⬝ᵥ v i = 0 ∧ q i ⬝ᵥ conjugated (v i) = 0)
    (G H : Panel) (h : visible_subtractions p q G H) :
    visible_mix (visible_choice v) G = visible_mix (visible_choice v) H := by
  obtain ⟨F,K,hF,hK,e⟩ := h
  let w := visible_choice v
  have a (i : Fin d) (t : Fin d → Fin 3) :
      ∑ u, w u * conj (w t) * (p i (u i) * F i u t) = 0 := by
    have b := visible_split v i _ (hv i).1 (fun u => F i u t)
      (fun u u' hu => hF i u u' hu t)
    calc
      _ = (∑ u, w u * (p i (u i) * F i u t)) * conj (w t) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun u _ => by ring
      _ = 0 := by rw [show (∑ u, w u * (p i (u i) * F i u t)) = 0 from b, zero_mul]
  have b (i : Fin d) (u : Fin d → Fin 3) :
      ∑ t, w u * conj (w t) * (q i (t i) * K i u t) = 0 := by
    simp only [w,visible_conj_choice,mul_assoc,← Finset.mul_sum]
    rw [visible_split (fun j => conjugated (v j)) i _ (hv i).2 (K i u)
      (fun t t' ht => hK i t t' ht u),mul_zero]
  unfold visible_mix
  simp only [e,mul_add,Finset.mul_sum,Finset.sum_add_distrib]
  refine add_eq_left.mpr (add_eq_zero_iff_eq_neg.mpr ?_)
  have a' : ∑ u, ∑ t, ∑ i, w u * conj (w t) * (p i (u i) * F i u t) = 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun t _ => by rw [Finset.sum_comm]; exact Finset.sum_eq_zero fun i _ => a i t
  have b' : ∑ u, ∑ t, ∑ i, w u * conj (w t) * (q i (t i) * K i u t) = 0 := by
    exact Finset.sum_eq_zero fun u _ => by rw [Finset.sum_comm]; exact Finset.sum_eq_zero fun i _ => b i u
  exact a'.trans (by rw [b',neg_zero])

#print axioms XuGap.visible_subtractions
#print axioms XuGap.visible_subtract
end XuGap
