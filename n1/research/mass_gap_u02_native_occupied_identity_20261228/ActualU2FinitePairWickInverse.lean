import XuGap.ActualU2FinitePairWick
namespace XuGap.ActualU2FinitePairWickInverse
noncomputable section
open CliffordAlgebra ActualU2SinglePairWick ActualU2FinitePairWick ActualU2PairParticleHole ActualU2CenteredWickInverse ActualU2FieldExteriorRepresentation
variable {V:Type*} [AddCommGroup V] [Module ℂ V]
local notation "E" => ExteriorAlgebra ℂ V
def invertPair (p:PairContraction V) (x:E):E :=
  x+p.1 • contractLeft p.2.2 (contractLeft p.2.1 x)
theorem contractPair_square (d e:Module.Dual ℂ V) (x:E):
    contractLeft e (contractLeft d (contractLeft e (contractLeft d x)))=0 := by
  rw [contractLeft_comm (d:=d) (d':=e),map_neg,contractLeft_contractLeft,neg_zero]
theorem invertPair_left (p:PairContraction V) (x:E):invertPair p (applyPair p x)=x := by
  unfold invertPair applyPair
  simp only [map_sub,map_smul,contractPair_square,smul_zero,sub_zero]
  abel
theorem invertPair_right (p:PairContraction V) (x:E):applyPair p (invertPair p x)=x := by
  unfold invertPair applyPair
  simp only [map_add,map_smul,contractPair_square,smul_zero,add_zero]
  abel
def finiteInversePairWick (L:List (PairContraction V)) (x:E):E :=
  L.foldl (fun z p=>invertPair p z) x
theorem finite_pair_inverse_left (L:List (PairContraction V)) (x:E):
    finiteInversePairWick L (finitePairWick L x)=x := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    change finiteInversePairWick L (invertPair p (applyPair p (finitePairWick L x)))=x
    rw [invertPair_left,ih]
theorem finite_pair_inverse_right (L:List (PairContraction V)) (x:E):
    finitePairWick L (finiteInversePairWick L x)=x := by
  induction L generalizing x with
  | nil => rfl
  | cons p L ih =>
    change applyPair p (finitePairWick L (finiteInversePairWick L (invertPair p x)))=x
    rw [ih,invertPair_right]
theorem centered_contact_inverse_pairs {p:ℕ} (plus:Fin p→Bool) (x:PFock p):
    (contactRemoval plus).symm x=finiteInversePairWick (nativeContactPairs plus) x := by
  apply (contactRemoval plus).injective
  rw [LinearEquiv.apply_symm_apply]
  change x=changeForm (contactB_zeroQuadratic plus) (finiteInversePairWick (nativeContactPairs plus) x)
  rw [actual_contact_wick_pair_product,finite_pair_inverse_right]
#print axioms contractPair_square
#print axioms invertPair_left
#print axioms invertPair_right
#print axioms finite_pair_inverse_left
#print axioms finite_pair_inverse_right
#print axioms centered_contact_inverse_pairs
end
end XuGap.ActualU2FinitePairWickInverse
