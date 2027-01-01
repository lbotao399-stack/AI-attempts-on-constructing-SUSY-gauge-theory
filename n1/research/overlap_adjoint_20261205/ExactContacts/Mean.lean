import ExactContacts.PlusAt
import LatticeLinks.Trace
import OrderedIndex.Smear
import LatticeCharacter.Plus
import LatticeDag.Ordered.Root

/-!
# The exact subtracted number on A

The index theorem acts on the insertion before ordering. It is used
on each link field of nonzero gauge weight. Division takes place
only after integrating the undivided coefficient.
-/

noncomputable section
open GoT LatticeGap LatticeGap.Xi LatticeDag LatticeDag.Ordered
open XuGap (ActualU1FiniteRegulator)
open XuGap.ActualFiniteSU2OverlapU01 OrderedIndex
namespace ExactContacts

theorem charged_zero (r : ActualU1FiniteRegulator) (U : r.gaugeConfig)
    (h : gaugeDensity r.beta U ≠ 0) (A : Obs r.geometry.n) {c : ℂ}
    (hc : c ≠ 1) (e : twist _ Complex.I A = c • A) :
    berezin U 0 (order A) = 0 := by
  have t := (quarter_iff r U h).mpr (LatticeLinks.four r U h) A
  rw [e,map_smul,map_smul,smul_eq_mul] at t
  have d : (c - 1) * berezin U 0 (order A) = 0 := by rw [sub_mul,t,one_mul,sub_self]
  exact (mul_eq_zero.mp d).resolve_left (sub_ne_zero.mpr hc)

theorem plus_null (r : ActualU1FiniteRegulator) (U : r.gaugeConfig)
    (h : gaugeDensity r.beta U ≠ 0) (a : ℝ) (x : Site r.geometry.n) :
    berezin U 0 (order (polyAt a U x plusRaw)) = 0 :=
  charged_zero r U h _ (by norm_num : (-1 : ℂ) ≠ 1)
    (by rw [quarter_site,LatticeCharacter.plus_raw,map_neg,neg_one_smul])

variable {P : Programme} (X : LatticeGap.Xi.Auxiliary P) (i N : ℕ) (f : Test)

theorem plus_density (U : Config (P.tr.size i N)) :
    (gaugeDensity (P.tr.β i N) U : ℂ) * berezin U 0 (order (plusSmear X i N f U)) = 0 := by
  by_cases h : gaugeDensity (P.tr.β i N) U = 0
  · simp [h]
  have t (x : Site (P.tr.size i N)) :
      berezin U 0 (order (polyAt (P.tr.a N) U x plusRaw)) = 0 :=
    plus_null (regulator P.tr i N) U h (P.tr.a N) x
  simp only [plusSmear,map_sum,map_smul,t,smul_zero,Finset.sum_const_zero,mul_zero]

theorem order_mean_zero :
    expect (P.tr.β i N) 0 (fun U => order (plusSmear X i N f U)) = 0 := by
  simp only [expect,plus_density,MeasureTheory.integral_zero,zero_div]

theorem plus_good : plusSmear X i N f ∈ Compact.Good (P.tr.size i N) := by
  have e : plusSmear X i N f = (X.Z i N : ℂ) •
      ∑ x, (P.tr.a N ^ 4 : ℂ) • f (P.tr.pos i N x) •
        fun U => polyAt (P.tr.a N) U x plusRaw := by
    funext U
    simp only [plusSmear,Pi.smul_apply,Finset.sum_apply]
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun x _ =>
    Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Compact.good_poly _ x _)))

theorem mean_number :
    expect (P.tr.β i N) 0 (plusSmear X i N f) = plusNumber P.tr i N (X.Z i N) f := by
  apply sub_eq_zero.mp
  rw [← BoundsSplit.expect_centred (Ordered.vac_zero P i N) (plus_good X i N f)]
  refine Eq.trans (congrArg (expect (P.tr.β i N) 0) ?_) (order_mean_zero X i N f)
  exact funext fun U => (plus_sum i N _ f U).symm

theorem exact_mean :
    expect (P.tr.β i N) 0 (plusSmear X i N f) =
      3 * (X.Z i N : ℂ) * (P.tr.a N : ℂ) * ∑ x, f (P.tr.pos i N x) := by
  rw [mean_number,plus_number_simple]

theorem ordinary_plus_massless (h : P.tr.Massless) (U : Config (P.tr.size i N)) :
    plusA X i N f U = order (plusSmear X i N f U) := by
  rw [plusA,h i N,mean_number,Algebra.algebraMap_eq_smul_one]
  exact (plus_sum i N _ f U).symm

end ExactContacts
