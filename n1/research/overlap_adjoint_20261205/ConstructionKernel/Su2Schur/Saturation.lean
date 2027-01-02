import Su2Schur.Completing

/-! With all coarse slots filled the fine functional has precision A. Descending from this top degree fixes the coarse functional even on singular backgrounds. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Schur
open XuGap.Su2Construction.Joint
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

open CliffordAlgebra
variable {n l : ℕ}


theorem top_times_letter (g : Fin (slotCount n) → Test (Slot n)) (u : Test (Slot n)) :
    blade g * gen u = 0 := by
  rw [← blade_snoc]
  apply high_blade
  rw [Fintype.card_congr (slotOrder n),Fintype.card_fin]
  exact Nat.lt_succ_self _

theorem read_constant (p : Bra (Slot n)) (g : Fin (slotCount n) → Test (Slot n)) :
    p * blade g = Block.empty n p • blade g := by
  induction p using CliffordAlgebra.right_induction with
  | algebraMap c => rw [AlgHom.commutes,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul]; rfl
  | add a b ha hb => rw [add_mul,ha,hb,map_add,add_smul]
  | mul_ι v p _ =>
    have he : gen v * blade g = 0 := by
      have h := high_blade (k:=slotCount n + 1)
        (by rw [Fintype.card_congr (slotOrder n),Fintype.card_fin]; exact Nat.lt_succ_self _)
        (Fin.cons v g)
      simpa only [blade_head,Fin.cons_zero,Fin.cons_succ] using h
    change p * gen v * blade g = Block.empty n (p * gen v) • _
    rw [mul_assoc,he,mul_zero,map_mul,empty_letter,mul_zero,zero_smul]

variable [NeZero l] (D : Op l) (J : Matrix (Slot n) (Slot l) ℂ)

def rightRead (p : Bra (Slot n)) : Ket (Slot l) :=
  (ordered D).comp (LinearMap.mulLeft ℂ (pull J (1/3) p))

def leftRead : Ket (Slot n) := (ordered D).comp (pull J (1/3))

theorem top_equation (hd : Dᵀ = -D) (f : Fin (slotCount n) → Test (Slot n)) :
    equation (augmented D J) (rightRead D J (blade f)) := by
  intro i q
  have hc := complete D J hd (Pi.single i 1) (blade f) q
  rw [Matrix.single_vecMul,one_smul,coordinate_pairing,top_times_letter,
    show joint D J 0 q = 0 by rw [joint,map_zero,zero_mul,map_zero],zero_sub] at hc
  exact hc

theorem top_schur (hd : Dᵀ = -D) (f : Fin (slotCount n) → Test (Slot n)) :
    rightRead D J (blade f) =
      Block.empty n (wick n (-(1/3)) (blade f)) • ordered (augmented D J) := by
  have hs := berezin_equation _ (augmented_skew D J hd)
  refine Joint.unique _ _ _ (top_equation D J hd f) ?_ ?_
  · intro i p
    rw [LinearMap.smul_apply,LinearMap.smul_apply,hs i,smul_neg]
  intro g
  change ordered D (pull J (1/3) (blade f) * blade g) = Block.empty n (wick n (-(1/3)) (blade f)) • ordered (augmented D J) (blade g)
  rw [read_constant,pull_apply,empty_map,map_smul,on_top D (augmented D J)]

theorem reduced_equation (hd : Dᵀ = -D) (ha : IsUnit (augmented D J)) :
    equation (reduced D J) (leftRead D J) := by
  intro i p
  have he := coarse_parts D J (Pi.single i 1) p 1
  rw [Matrix.single_vecMul,one_smul,coordinate_pairing,source_step D J hd ha,
    last_letter,involute_involute,contractLeft_one,show ∀ a, joint D J a 0 = 0 by
      intro a; rw [joint,mul_zero,map_zero],sub_zero] at he
  simp only [joint,mul_one] at he
  have hg : gen (reduced D J i) =
      gen (precision n i) - gen (precision n i ᵥ* J ᵥ* response D J) := by
    exact map_sub (ExteriorAlgebra.ι ℂ) _ _
  rw [hg,sub_mul,map_sub]
  change ordered D (pull J (1/3) (gen (precision n i) * p)) - _ = _
  rw [he]
  change _ - ordered D (pull J (1/3) (gen (precision n i ᵥ* J ᵥ* response D J) * p)) =
    -ordered D (pull J (1/3) (contractLeft (coordinate i) p))
  abel

end XuGap.Su2Construction.Schur
end
