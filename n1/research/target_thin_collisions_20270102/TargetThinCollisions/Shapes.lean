import TargetThinCollisions.Letters

/-! For a mask vanishing on repeated slots, sum all six labels without any restrictions. -/

namespace TargetThinCollisions
noncomputable section
open Finset Filter MeasureTheory TargetMassCoefficients
open Paper hiding factors word
open YM.CF YM.Lattice YM.CF.Lat TargetWardResponse
open TargetCenteredSusceptibility DoubledMassTarget DoubledMassNativePhase
open DoubledMassNativeJets DoubledMassNativeIntegrability DoubledMassNativeReparam
open TargetBilinearContacts TargetThinOrders TargetThinPolynomials TargetReconstruction
open scoped Matrix.Norms.L2Operator Topology ComplexOrder
open TargetThinSinglets TargetLocalPairMass TargetDistinctPairContacts TargetOccupationCoefficients
open Classical
variable {j : ℕ}
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ} {Z : Matrix Paper.Field Paper.Field ℂ}
variable {d h a : ℝ}

def shape (v : Fin j → Slot N) : Fin j → Paper.Lattice N := fun i => (v i).1

def cover (N : ℕ+) (j : ℕ) :
    ((Fin j → Paper.Lattice N) × (Fin j → Colour)) ≃ (Fin j → Slot N) where
  toFun u := attach u.1 u.2
  invFun v := (shape v,fun i => (v i).2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem sum_spatial (β : ℝ) (hc : IsCutoff c) (g : (Fin j → Paper.Lattice N) → ℂ)
    (vanish : ∀ v : Fin j → Slot N, ¬ Function.Injective v → g (shape v) = 0) :
    ∑ v ∈ injective N j, g (shape v) * weight β hc v =
      ∑ x, g x * TargetCenteredSusceptibility.read N β c hc (insertion x) := by
  rw [injective,Finset.sum_filter,← Equiv.sum_comp (cover N j),Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [spatial_price,Finset.mul_sum]
  refine sum_congr rfl fun u _ => ?_
  dsimp only [cover, Equiv.coe_fn_mk]
  change (if Function.Injective (attach x u) then g x * weight β hc (attach x u)
    else 0) = _
  split
  · rfl
  · rename_i hx
    have e : g x = 0 := vanish (attach x u) hx
    rw [e,zero_mul]

theorem repeated (hh : 0 < h) (v : Fin j → Slot N) (hv : ¬ Function.Injective v) :
    collision d h (locations a (shape v)) := by
  unfold Function.Injective at hv
  push Not at hv
  obtain ⟨i,k,e,ne⟩ := hv
  have f : locations a (shape v) i = locations a (shape v) k := by
    simp only [locations,shape,e]
  rcases lt_or_gt_of_ne ne with g|g
  · exact ⟨i,k,g,0,by simpa only [f,sub_self,move_zero,norm_zero] using hh⟩
  · exact ⟨k,i,g,0,by simpa only [f,sub_self,move_zero,norm_zero] using hh⟩

end
end TargetThinCollisions

#print axioms TargetThinCollisions.shape
#print axioms TargetThinCollisions.cover
#print axioms TargetThinCollisions.sum_spatial
#print axioms TargetThinCollisions.repeated
