import ExactContacts.Colors
import LatticeDag.TwistedReal

/-!
# Smearing the descended doublets

At a cover site the physical power is a⁻³. Its product with the
lattice volume element is a. Every sheet, test value and colour
is retained. The independent A calculation identifies the number.
-/

noncomputable section
open scoped Matrix ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open LatticeGap.Xi

def atSite (a : ℝ) (U : Config n) (y : Site (2*n)) : Obs n :=
  Magnetic.polyAt a U y plusRaw - (3 * ((a ^ (-3 : ℝ) : ℝ) : ℂ)) • (1 : Obs n)

theorem read_plus {a : ℝ} (ha : 0 < a) (U : Config n) (y : Site (2*n)) :
    letters (Magnetic.polyAt a U y plusRaw) =
      ((a ^ (-3 : ℝ) : ℝ) : ℂ) • ∑ i, slot (second (Magnetic.fold y,i)) *
        slot (first (Magnetic.fold y,i)) := by
  rw [LatticeDag.Xi.plus_simple]
  simp only [map_smul,map_sum,map_sub,map_mul,Finset.sum_sub_distrib,doublet ha]
  have e : (∑ i : Fin 3, slot (Magnetic.fold y,0,i) * slot (Magnetic.fold y,1,i)) =
      -(∑ i : Fin 3, slot (Magnetic.fold y,1,i) * slot (Magnetic.fold y,0,i)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ => slot_skew _ _
  rw [e,smul_neg,sub_neg_eq_add,← two_smul ℂ,smul_smul,show (1/2 : ℂ)*2 = 1 by norm_num,
    one_smul]
  rfl

theorem read_site {a : ℝ} (ha : 0 < a) (U : Config n) (y : Site (2*n)) :
    letters (atSite a U y) = ((a ^ (-3 : ℝ) : ℝ) : ℂ) • ∑ i, mark (Magnetic.fold y,i) := by
  simp only [atSite,map_sub,map_smul,map_one,read_plus ha,mark,Finset.sum_sub_distrib,
    smul_sub,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ,smul_smul]
  norm_num
  rw [mul_comm (3 : ℂ)]

variable {P : Programme} (X : Auxiliary P) (i N : ℕ) (f : GoT.Test)

def smear (U : Config (X.size N)) : Obs (X.size N) :=
  (X.Z i N : ℂ) • ∑ y, (P.tr.a N ^ 4 : ℂ) • f (X.pos N y) • atSite (P.tr.a N) U y

def weighted : Bra (Slot (X.size N)) :=
  ∑ y, f (X.pos N y) • ∑ c, mark (Magnetic.fold y,c)

theorem volume_power {a : ℝ} (ha : 0 < a) :
    (a : ℂ)^4 * ((a ^ (-3 : ℝ) : ℝ) : ℂ) = (a : ℂ) := by
  rw [Real.rpow_neg ha.le,show (3 : ℝ) = (3 : ℕ) by norm_num,Real.rpow_natCast,
    Complex.ofReal_inv,Complex.ofReal_pow]
  have e := Complex.ofReal_ne_zero.mpr ha.ne'
  field_simp
  ring

theorem read_smear (U : Config (X.size N)) :
    letters (smear X i N f U) =
      ((X.Z i N : ℂ) * (P.tr.a N : ℂ)) • weighted X N f := by
  simp only [smear,map_smul,map_sum,read_site (P.tr.a_pos N),weighted,Finset.smul_sum,
    smul_smul]
  refine Finset.sum_congr rfl fun y _ => ?_
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 1
  linear_combination (X.Z i N : ℂ) * f (X.pos N y) * volume_power (P.tr.a_pos N)

end ExactContacts.Marked
