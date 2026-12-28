import XuGap.ContactExchange

/-!
# A finite triangular change of all raw source coefficients

The conclusion holds in any complex subspace of functions on link
configurations. It is an equality before gauge integration.
-/

noncomputable section
open Matrix Equiv
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {k : ℕ} {r : ActualU1FiniteRegulator} (M : Submodule ℂ (r.gaugeConfig → ℂ))

def jointIncluded (r : ActualU1FiniteRegulator) (M : Submodule ℂ (r.gaugeConfig → ℂ)) (k : ℕ) :
    Prop := ∀ B F : Matrix (Fin k) r.slots ℂ, jointCoefficient r B F ∈ M

theorem jointCoefficient_last_mem (h : jointIncluded r M k)
    (B F : Matrix (Fin (k+2)) r.slots ℂ) :
    jointCoefficient r B F - jointCoefficient r B (F.updateRow (Fin.natAdd k (1:Fin 2)) 0) ∈ M := by
  obtain ⟨C,u,w,rfl⟩ := appendedRows_decompose B
  obtain ⟨G,g,f,rfl⟩ := appendedRows_decompose F
  rw [appendedRows_update,jointCoefficient_last]
  exact M.add_mem (M.smul_mem _ (h C G)) (M.sum_mem (fun _ _ => M.smul_mem _ (h _ _)))

theorem jointCoefficient_erase (h : jointIncluded r M k)
    (B F : Matrix (Fin (k+2)) r.slots ℂ) (i : Fin (k+2)) :
    jointCoefficient r B F - jointCoefficient r B (F.updateRow i 0) ∈ M := by
  let l := Fin.natAdd k (1:Fin 2)
  let π := Equiv.swap l i
  have hp : π l = i := swap_apply_left _ _
  have he := jointCoefficient_last_mem M h (B.submatrix π id) (F.submatrix π id)
  rw [← exchange_update F π l,hp,jointCoefficient_perm,jointCoefficient_perm,
    ← smul_sub] at he
  have ht := M.smul_mem (permutationWeight π) he
  rwa [smul_smul,permutationWeight_square,one_smul] at ht

theorem jointCoefficient_mod (h : jointIncluded r M k)
    (B F : Matrix (Fin (k+2)) r.slots ℂ) :
    jointCoefficient r B F - jointCoefficient r B 0 ∈ M := by
  let G (s : Finset (Fin (k+2))) := Matrix.of fun j => if j ∈ s then F j else 0
  have he (s : Finset (Fin (k+2))) : jointCoefficient r B (G s) - jointCoefficient r B 0 ∈ M := by
    induction s using Finset.induction_on with
    | empty =>
      have hz : G ∅ = 0 := by ext; simp [G]
      rw [hz,sub_self]
      exact M.zero_mem
    | @insert i s hi ih =>
      have hx : (G (insert i s)).updateRow i 0 = G s := by
        ext j a
        by_cases hj : j = i <;> simp [G,updateRow_apply,hj,hi]
      have hv := jointCoefficient_erase M h B (G (insert i s)) i
      rw [hx] at hv
      simpa only [sub_add_sub_cancel] using M.add_mem hv ih
  have ht : G Finset.univ = F := by ext; simp [G]
  simpa only [ht] using he Finset.univ

end XuGap

#print axioms XuGap.jointCoefficient_last_mem
#print axioms XuGap.jointCoefficient_erase
#print axioms XuGap.jointCoefficient_mod
