import TargetContactJets.Linear

/-! Finite symmetry averaging on actual coefficient tables. The intertwining identity is only a row identity. No sector is required to be preserved by the symmetry. -/

namespace TargetContactJets
noncomputable section
open MeasureTheory Filter Topology
open scoped ContDiff
open TargetGradedClusters TargetPlaneJets
variable {ι : Type*} {d : ι → ℕ} {m : ℕ}
open scoped ComplexConjugate
variable {R : Type*}
variable {G : Type*} [Group G] [Fintype G]
def average (ρ : G →* Module.End ℝ (Data d)) (u : Data d) : Data d :=
  (Fintype.card G:ℝ)⁻¹ • ∑ g, ρ g u

theorem fixed (ρ : G →* Module.End ℝ (Data d)) (u : Data d) (h : G) :
    ρ h (average ρ u) = average ρ u := by
  rw [average,map_smul,map_sum]
  apply congrArg (fun v : Data d => (Fintype.card G:ℝ)⁻¹ • v)
  simpa only [Equiv.coe_mulLeft,map_mul,Module.End.mul_apply] using
    Equiv.sum_comp (Equiv.mulLeft h) (fun g => ρ g u)

theorem keep_zero (ρ : G →* Module.End ℝ (Data d)) (u : Data d)
    (h : ∀ g, NoSingleton (ρ g u)) : NoSingleton (average ρ u) := by
  intro j w
  rw [average,Pi.smul_apply,Finset.sum_apply]
  simp only [fun g => h g j w,Finset.sum_const_zero,smul_zero]

def Symmetric (system : R → Row d) (ρ : G →* Module.End ℝ (Data d))
    (σ : G → Module.End ℝ (Output system)) : Prop :=
  (∀ g u, operator system (ρ g u) = σ g (operator system u)) ∧
  (∀ g, σ g (target system) = target system) ∧
  (∀ g u, NoSingleton u → NoSingleton (ρ g u))

theorem preserve (system : R → Row d) {ρ : G →* Module.End ℝ (Data d)}
    {σ : G → Module.End ℝ (Output system)} (h : Symmetric system ρ σ)
    {u : Data d} (s : operator system u = target system) :
    operator system (average ρ u) = target system := by
  rw [average,map_smul,map_sum]
  simp only [h.1,s,h.2.1,Finset.sum_const,Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀]
  exact_mod_cast Fintype.card_ne_zero

end
end TargetContactJets

#print axioms TargetContactJets.average
#print axioms TargetContactJets.fixed
#print axioms TargetContactJets.keep_zero
#print axioms TargetContactJets.Symmetric
#print axioms TargetContactJets.preserve
