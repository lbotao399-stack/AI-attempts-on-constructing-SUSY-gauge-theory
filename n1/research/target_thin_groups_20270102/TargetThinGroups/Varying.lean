import TargetThinGroups.UniformStep

/-! The bounds on L and J are local to each level. The exponent K is fixed while both actual parameters may vary with the realization. -/

namespace TargetThinGroups
noncomputable section
open Filter Topology
variable {a b c C K L η r x y z : ℝ} {m n s l q : ℕ}
variable {J D B t P ρ p g h v : ℝ}
variable {X p₀ g₀ h₀ : ℕ → ℝ}
open Finset
variable {L₀ J₀ : ℕ → ℝ}
def varying (L₀ J₀ : ℕ → ℝ) (D c K B C r ρ P : ℝ) (X p₀ g₀ h₀ : ℕ → ℝ) (q l n : ℕ) : Prop :=
  h₀ n = 0 ∧
  ∀ i, l ≤ i → i < n →
    1 ≤ L₀ i ∧ L₀ i ≤ X i ∧ J₀ i ≤ X i ^ K ∧
    X i ≤ X (i+1) ∧ 0 ≤ p₀ i ∧
    p₀ i ≤ B * X i ^ ((1:ℝ)/40) ∧ p₀ i ≤ P * rise (X i) (X q) ∧
    0 ≤ g₀ (i+1) ∧
    g₀ (i+1) ≤ ordinary C r (X (i+1)) + thin C ρ P (X (i+1)) (X q) ∧
    0 ≤ h₀ (i+1) ∧
    step (L₀ i) D c (J₀ i) (X i) (p₀ i) (g₀ (i+1)) (h₀ (i+1)) (h₀ i)

theorem normalize (a : ∀ i ≥ l, eligible D c K (X i)) (hc : 0 < c)
    (v : varying L₀ J₀ D c K B C r ρ P X p₀ g₀ h₀ q l n) :
    inputs 1 D (c/2) 1 B C r ρ P X p₀ g₀ h₀ q l n := by
  refine ⟨v.1,?_⟩
  intro i il ni
  obtain ⟨hl,hr,j,t,u,b,d,e,f,y,s⟩ := v.2 i il ni
  exact ⟨t,u,b,d,e,f,y,uniform_step (a i il) hc hl hr j u y s⟩

def varying_sum (L₀ J₀ : ℕ → ℝ) (D c : ℝ) (X Y p₀ g₀ h₀ : ℕ → ℝ) (l n : ℕ)
    (S : ℕ → Finset ℕ) :=
  ∑ i ∈ Ico l n, ∑ j ∈ S i, increment (L₀ i) D c (J₀ i)
    (X i) (Y i) (p₀ i) (g₀ (i+1)) (h₀ (i+1)) j

theorem normalize_sum (a : ∀ i ≥ l, eligible D c K (X i)) (hc : 0 < c)
    (v : varying L₀ J₀ D c K B C r ρ P X p₀ g₀ h₀ q l n)
    {Y : ℕ → ℝ} (hy : ∀ i ∈ Ico l n, 1 ≤ Y i ∧ Y i ≤ X i) (S : ℕ → Finset ℕ) :
    varying_sum L₀ J₀ D c X Y p₀ g₀ h₀ l n S ≤ drift 1 D (c/2) 1 X Y p₀ g₀ h₀ l n S := by
  refine sum_le_sum fun i h => sum_le_sum fun j _ => ?_
  obtain ⟨il,ni⟩ := mem_Ico.mp h
  obtain ⟨hl,hr,b,_,u,_,_,_,_,y,_⟩ := v.2 i il ni
  exact uniform_increment (a i il) hc hl hr b u y (hy i h).1 j

end
end TargetThinGroups

#print axioms TargetThinGroups.varying
#print axioms TargetThinGroups.normalize
#print axioms TargetThinGroups.varying_sum
#print axioms TargetThinGroups.normalize_sum
