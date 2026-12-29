import ChargeSecondEnergy

/-!
# The common domain of all ordered two-charge products equals the Hamiltonian domain
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5400
open Continuum (Sector Motion Generators Charges Grading Ops)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {g : Generators m}
    {e : Grading s} {q : Charges g e}

theorem energy_to_form (s : Sector D) (x : H) (a : x ∈ s.G.domain) :
    finiteEnergyForm s x := by
  obtain ⟨y,hy⟩ := LinearPMap.mem_domain_iff.mp a
  refine ⟨‖x‖*‖y‖,fun n => ?_⟩
  have b := (energy_cut_graph s x y).mp hy n
  change (⟪s.P n x,(s.energy (s.cut.core (Nat.cast_nonneg n) x):H)⟫_ℂ).re ≤ _
  rw [b]
  exact (re_inner_le_norm (𝕜 := ℂ) _ _).trans
    (mul_le_mul (s.cut.core_contract (Nat.cast_nonneg n) x)
      (s.cut.core_contract (Nat.cast_nonneg n) y) (norm_nonneg _) (norm_nonneg _))

theorem domain_action_form {T : Ops D} (r : reducesEnergy s T) (x y : H)
    (a : (x,y) ∈ T.unbounded.closure.graph) :
    finiteEnergyForm s y ↔ ∃ C : ℝ, ∀ n : ℕ,
      (⟪T.act (s.cut.core (Nat.cast_nonneg n) x),
        s.energy (T.act (s.cut.core (Nat.cast_nonneg n) x))⟫_ℂ).re ≤ C := by
  have h (n : ℕ) : T.act (s.cut.core (Nat.cast_nonneg n) x) =
      s.cut.core (Nat.cast_nonneg n) y := Subtype.ext ((cut_graph r x y).mp a n)
  simp_rw [h]
  rfl

theorem second_charge_domain (q : Charges g e) (x : H) :
    x ∈ s.G.domain ↔ ∀ i, ∃ u v : H,
      (x,u) ∈ (q.Q i).unbounded.closure.graph ∧
      (x,v) ∈ (q.Q i).unbounded.closure.adjoint.graph ∧
      finiteEnergyForm s u ∧ finiteEnergyForm s v := by
  constructor
  · intro a i
    obtain ⟨b,c⟩ := (chiral_form_domain q x).mpr (energy_to_form s x a) i
    obtain ⟨u,hu⟩ := LinearPMap.mem_domain_iff.mp b
    obtain ⟨v,hv⟩ := LinearPMap.mem_domain_iff.mp c
    refine ⟨u,v,hu,hv,?_⟩
    rw [(chiral_closures q i).1] at hv
    rw [domain_action_form (Q_energy q i) x u hu,domain_action_form (bar_energy q i) x v hv]
    obtain ⟨K,k⟩ := (energy_domain s x).mp a
    have h (n : ℕ) := mul_le_mul_of_nonneg_left (k n) (show (0:ℝ) ≤ 4 by norm_num)
    exact ⟨⟨4*K,fun n => (charge_energy_bound q i _).1.trans (h n)⟩,
      ⟨4*K,fun n => (charge_energy_bound q i _).2.trans (h n)⟩⟩
  intro h
  choose u v hu hv a b using h
  have k (i) := (domain_action_form (Q_energy q i) x (u i) (hu i)).mp (a i)
  have l (i) := (domain_action_form (bar_energy q i) x (v i)
    (by rw [← (chiral_closures q i).1]; exact hv i)).mp (b i)
  choose K hK using k
  choose L hL using l
  apply (energy_domain s x).mpr
  refine ⟨(∑ i, (K i+L i))/4,fun n => ?_⟩
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<4),mul_comm,← charge_energy_trace q]
  exact Finset.sum_le_sum fun i _ => add_le_add (hK i n) (hL i n)

theorem all_charge_products (q : Charges g e) (x : H) :
    x ∈ s.G.domain ↔ ∀ i, ∃ u v : H,
      (x,u) ∈ (q.Q i).unbounded.closure.graph ∧
      (x,v) ∈ (q.Q i).unbounded.closure.adjoint.graph ∧
      (∀ j, u ∈ (q.Q j).unbounded.closure.domain ∧
        u ∈ (q.Q j).unbounded.closure.adjoint.domain) ∧
      (∀ j, v ∈ (q.Q j).unbounded.closure.domain ∧
        v ∈ (q.Q j).unbounded.closure.adjoint.domain) := by
  simp_rw [chiral_form_domain]
  exact second_charge_domain q x

#print axioms XuGap.EnergyUnits.energy_to_form
#print axioms XuGap.EnergyUnits.domain_action_form
#print axioms XuGap.EnergyUnits.second_charge_domain
#print axioms XuGap.EnergyUnits.all_charge_products

end EnergyUnits
end XuGap
