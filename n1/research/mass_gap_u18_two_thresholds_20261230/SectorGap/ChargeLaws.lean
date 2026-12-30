import SectorGap.ChargeColumn
import SectorGap.PointColumn

/-!
# The full lower-Pauli algebra on the actual bands

Restrict the identities of the reconstructed model. The momentum columns
are prescribed by its joint spectral measure. Derivative uniqueness is
what identifies their normalization before taking the band of a product.
-/

noncomputable section
open XuGap
open scoped InnerProductSpace
namespace SectorGap.Register

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S : JointSpectrum H} {L ι : Type} [Group L] [TopologicalSpace L]
  (Z : ContinuumSector S L ι)

theorem q_band (i : Fin 2) (k : ℕ) (x : S.resolution.smooth) :
    S.resolution.band k (Z.fields.susy.Q i x) = (Q Z i).col k (S.resolution.band k x) := by
  rw [← q_act Z i,ActualRNDiagonalRegister.band]

theorem b_band (i : Fin 2) (k : ℕ) (x : S.resolution.smooth) :
    S.resolution.band k (Z.fields.susy.bar i x) = (B Z i).col k (S.resolution.band k x) := by
  rw [← b_act Z i,ActualRNDiagonalRegister.band]

theorem p_band (μ : Fin 4) (k : ℕ) (x : S.resolution.smooth) :
    S.resolution.band k (Z.fields.susy.P μ x) =
      (actualRNMomentumRegister S μ).col k (S.resolution.band k x) := by
  rw [← p_act Z μ,ActualRNDiagonalRegister.band]

theorem spin_band (i j : Fin 2) (k : ℕ) (x : S.resolution.smooth) :
    S.resolution.band k (bispinor Z.fields.susy.P i j x) =
      actualRNChargeBispinorCol (actualRNMomentumRegister S) i j k (S.resolution.band k x) := by
  unfold bispinor actualRNChargeBispinorCol
  split_ifs <;> simp [p_band]

theorem on_band (S : JointSpectrum H) (k : ℕ) (v : H) :
    S.resolution.band k (piece S k v) = S.resolution.band k v := by
  simp [piece,S.resolution.diagonal]

theorem block_eq (k : ℕ) (v : H) {A D : Module.End ℂ S.resolution.smooth} (e : A = D) :
    S.resolution.band k (A (piece S k v)) = S.resolution.band k (D (piece S k v)) := by
  rw [e]

theorem laws :
    ActualRNChargeBandLaws (actualRNMomentumRegister S) (Q Z) (B Z) where
  adj i := paired Z (chargeField Z i)
  mixed i j k v := by
    simpa only [LinearMap.add_apply,Module.End.mul_apply,LinearMap.smul_apply,
      Submodule.coe_add,Submodule.coe_smul,map_add,map_smul,q_band,b_band,spin_band,on_band]
      using block_eq k v (Z.fields.susy.mixed i j)
  qq i j k v := by
    simpa only [LinearMap.add_apply,Module.End.mul_apply,LinearMap.zero_apply,
      Submodule.coe_add,Submodule.coe_zero,map_add,map_zero,q_band,on_band]
      using block_eq k v (Z.fields.susy.qq i j)
  bb i j k v := by
    simpa only [LinearMap.add_apply,Module.End.mul_apply,LinearMap.zero_apply,
      Submodule.coe_add,Submodule.coe_zero,map_add,map_zero,b_band,on_band]
      using block_eq k v (Z.fields.susy.bb i j)
  commQ μ i k v := by
    simpa only [Module.End.mul_apply,q_band,p_band,on_band]
      using block_eq k v (Z.fields.susy.commQ μ i).eq
  commB μ i k v := by
    simpa only [Module.End.mul_apply,b_band,p_band,on_band]
      using block_eq k v (Z.fields.susy.commBar μ i).eq

#print axioms SectorGap.Register.spin_band
#print axioms SectorGap.Register.laws

end SectorGap.Register
