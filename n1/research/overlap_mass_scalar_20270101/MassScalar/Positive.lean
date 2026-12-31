import MassScalar.Rotation
import MassScalar.Tensor
import LatticeDag.PlusName

/-! Pass the actual marked polynomial to the classical quotient and an arbitrarily normalized name. -/

noncomputable section

open Filter Topology Set Function
open Matrix LatticeGap Recon.Quarter XuGap.ActualFiniteSU2OverlapU01 LatticeGap.Xi
namespace MassScalar

theorem form_sum : plusRaw = (1 / 2 : ℂ) • ∑ a, pair form (slot a) := by
  have swap (A : Fin 4 → Fin 4 → Fin 3 → Raw) :
      (∑ i, ∑ j, ∑ a, A i j a) = ∑ a, ∑ i, ∑ j, A i j a := by
    conv_lhs =>
      enter [2, i]
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  exact congrArg (fun x : Raw => (1 / 2 : ℂ) • x)
    (swap fun i j a => form i j • (slot a i * slot a j))

theorem plus_fixed {ρ σ : Fin 4} (h : ρ ≠ σ) :
    quarter ρ σ plusRaw = plusRaw := by
  rw [form_sum]
  simp only [map_smul, map_sum, quarter_pair, spin_form h]

theorem plus_name {n : LatticeDag.FieldNodes.Names} (k : LatticeDag.Xi.PlusName n)
    {ρ σ : Fin 4} (h : ρ ≠ σ) : lquarter ρ σ n.φ = n.φ := by
  obtain ⟨c, _, e⟩ := k
  have a : n.φ.1 = classicalZero.mkQ (c • plusRaw) := by rw [e, map_smul]
  apply Subtype.ext
  rw [lquarter_mk _ _ _ _ a, map_smul, plus_fixed h]
  exact a.symm

end MassScalar

#print axioms MassScalar.form_sum
#print axioms MassScalar.plus_fixed
#print axioms MassScalar.plus_name
