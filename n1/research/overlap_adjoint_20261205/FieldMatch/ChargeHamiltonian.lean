import ChargeBrackets

/-!
# Recovering the Hamiltonian graph from just the diagonal ordered products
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

def diagonalProducts (q : Charges g e) (x : H) (u v : Fin 2 → H) : Prop :=
  ∀ i, chargeProduct (q.Q i) (q.Q i).dagger x (u i) ∧
    chargeProduct (q.Q i).dagger (q.Q i) x (v i)

theorem diagonal_exists (q : Charges g e) {x : H} (h : x ∈ s.G.domain) :
    ∃ u v, diagonalProducts q x u v := by
  have a (i : Fin 2) : ∃ y z : H, chargeProduct (q.Q i) (q.Q i).dagger x y ∧
      chargeProduct (q.Q i).dagger (q.Q i) x z := by
    obtain ⟨r,t,hr,ht,kr,kt⟩ := (all_charge_products q x).mp h i
    obtain ⟨y,hy⟩ := LinearPMap.mem_domain_iff.mp (kt i).1
    obtain ⟨z,hz⟩ := LinearPMap.mem_domain_iff.mp (kr i).2
    rw [(chiral_closures q i).1] at ht hz
    exact ⟨y,z,⟨t,ht,hy⟩,⟨r,hr,hz⟩⟩
  choose u v k using a
  exact ⟨u,v,k⟩

theorem diagonal_trace_cut (q : Charges g e) {x : H} {u v : Fin 2 → H}
    (a : diagonalProducts q x u v) (n : ℕ) :
    (4:ℂ) • (s.energy (s.cut.core (Nat.cast_nonneg n) x):H) =
      s.P n (∑ i, (u i+v i)) := by
  have k (i : Fin 2) :
      ((q.physical.Q i * q.physical.bar i + q.physical.bar i * q.physical.Q i)
        (s.cut.core (Nat.cast_nonneg n) x):H) = s.P n (u i+v i) :=
    anticommutator_cut (Q_energy q i) (bar_energy q i) (a i).1 (a i).2 n
  rw [Fin.sum_univ_two,map_add,← k,← k,← Submodule.coe_add,← LinearMap.add_apply,
    ← Fin.sum_univ_two (fun i =>
      q.physical.Q i * q.physical.bar i + q.physical.bar i * q.physical.Q i),
    q.physical.trace,q.time,LinearMap.smul_apply,Submodule.coe_smul]

theorem hamiltonian_diagonal (q : Charges g e) (x y : H) :
    (x,y) ∈ s.G.graph ↔ ∃ u v : Fin 2 → H, diagonalProducts q x u v ∧
      (∑ i, (u i+v i)) = (4:ℂ) • y := by
  constructor
  · intro a
    obtain ⟨u,v,h⟩ := diagonal_exists q (LinearPMap.mem_domain_of_mem_graph a)
    refine ⟨u,v,h,tendsto_nhds_unique (s.exhaust _) (((s.exhaust y).const_smul (4:ℂ)).congr' ?_)⟩
    filter_upwards with n
    exact (congrArg (fun r : H => (4:ℂ) • r) ((energy_cut_graph s x y).mp a n).symm).trans
      (diagonal_trace_cut q h n)
  rintro ⟨u,v,a,b⟩
  apply (energy_cut_graph s x y).mpr
  intro n
  have h := diagonal_trace_cut q a n
  rw [b,map_smul] at h
  exact smul_right_injective _ (show (4:ℂ) ≠ 0 by norm_num) h

theorem diagonal_domain (q : Charges g e) (x : H) :
    x ∈ s.G.domain ↔ ∃ u v, diagonalProducts q x u v := by
  refine ⟨diagonal_exists q,?_⟩
  rintro ⟨u,v,h⟩
  apply LinearPMap.mem_domain_iff.mpr
  refine ⟨(4:ℂ)⁻¹ • (∑ i, (u i+v i)), (hamiltonian_diagonal q x _).mpr ⟨u,v,h,?_⟩⟩
  rw [smul_smul,mul_inv_cancel₀ (by norm_num : (4:ℂ) ≠ 0),one_smul]

#print axioms XuGap.EnergyUnits.diagonal_exists
#print axioms XuGap.EnergyUnits.diagonal_trace_cut
#print axioms XuGap.EnergyUnits.hamiltonian_diagonal
#print axioms XuGap.EnergyUnits.diagonal_domain

end EnergyUnits
end XuGap
