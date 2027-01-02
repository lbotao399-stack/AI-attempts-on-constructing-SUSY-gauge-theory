import ExactContacts.Inverse
import ExactContacts.Singlet
import LatticeGap.Checks.Bilinear
import LatticeDag.TwistedReal

/-!
# Sign and normalization of the plus insertion

The ordered polynomial removes three units in lattice normalization.
Cleaning gives back the literal bilinear; the number is kept in the
test jet. The calculation is prior to the Grassmann quotient.
-/

noncomputable section
open LatticeGap LatticeGap.Xi LatticeDag.Symmetry SectorGap.LocalOrder
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
namespace ExactContacts

theorem plus_difference : plusRaw = (1/2 : ℂ) • (singletRaw 1 0 - singletRaw 0 1) := by
  rw [plusRaw,LatticeDag.Xi.plus_matrix]
  congr 1
  rw [LatticeDag.Xi.plus_sum (fun α i => FreeAlgebra.ι ℂ ((.gluino [] α,i) : Factor))]
  simp only [singletRaw,word_cons,word_nil,mul_one,Finset.sum_sub_distrib]

theorem wick_bare (α β : Fin 4) :
    wick fermion Wick.pairing (singletRaw α β) =
      singletRaw α β - (3 * chargeSpin α β) • (1 : Raw) := by
  have b : Blocks.kernel [] [] = 1 := by
    simp [Blocks.kernel,Blocks.axes,Blocks.block,Blocks.returns]
  simp only [singletRaw,word_cons,word_nil,mul_one,map_sum,wick_pair,Wick.pairing,
    Wick.metric,b,if_true,one_mul,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ,smul_smul]
  norm_num

theorem wick_plus : wick fermion Wick.pairing plusRaw = plusRaw - (3 : ℂ) • (1 : Raw) := by
  have h : chargeSpin 1 0 = 1 ∧ chargeSpin 0 1 = -1 := by
    rw [chargeSpin_literal]; exact ⟨rfl,rfl⟩
  rw [plus_difference,map_smul,map_sub,wick_bare,wick_bare,h.1,h.2]
  module

theorem plus_scale {a : ℝ} (ha : 0 < a) (s : ℝ) :
    Wick.scaleBy a s plusRaw = Wick.unit a s 6 • plusRaw := by
  have h (α β : Fin 4) : Wick.scaleBy a s (singletRaw α β) =
      Wick.unit a s 6 • singletRaw α β := by
    simp only [singletRaw,map_sum,Wick.scaleBy_word ha,Finset.smul_sum]
    rfl
  rw [plus_difference,map_smul,map_sub,h,h,← smul_sub,smul_comm]

theorem constant_plus : Wick.constant plusRaw = 0 := by
  simp only [plus_difference,singletRaw,word_cons,map_smul,map_sum,map_sub,map_mul,
    Wick.constant,FreeAlgebra.lift_ι_apply,zero_mul,Finset.sum_const_zero,sub_zero,smul_zero]

theorem plus_unit {a : ℝ} (ha : 0 < a) :
    unitAt a plusRaw = -3 * ((a ^ (-3 : ℝ) : ℝ) : ℂ) := by
  rw [unit_apply,plus_scale ha,map_smul,wick_plus,map_smul,map_sub,map_smul,constant_plus,
    map_one,smul_eq_mul,smul_eq_mul]
  norm_num [Wick.unit]
  ring

theorem plain_plus {a : ℝ} (ha : 0 < a) : plainAt a plusRaw = plusRaw := by
  have e : Wick.clean (wick fermion Wick.pairing plusRaw) = plusRaw := by
    rw [Wick.clean_apply,wick_plus,map_sub,map_smul,constant_plus,map_one,zero_sub,
      smul_eq_mul,mul_one,neg_smul,sub_neg_eq_add,sub_add_cancel]
  rw [plain_apply,plus_scale ha,map_smul,map_smul,e,← plus_scale ha]
  simpa only [neg_neg] using Wick.scaleBy_inv ha (-1) plusRaw

variable {tr : Trajectory} (R : Renormalization tr)

theorem ordinary_plus (i N : ℕ) (V : Label) (c : ℂ)
    (e : R.ren i N V = Finsupp.single [] (c • plusRaw)) :
    (ordinary R).ren i N V = Finsupp.single [] (c • plusRaw) := by
  apply Finsupp.ext
  intro γ
  rw [ordinary_row,e,Finsupp.single_apply]
  split <;> simp [plain_plus (tr.a_pos N)]

end ExactContacts
