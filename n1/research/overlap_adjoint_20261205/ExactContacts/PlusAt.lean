import ExactContacts.PeriodicSmear

/-! # The same local bilinear identity at both boundary conditions -/

noncomputable section
open GoT LatticeGap LatticeGap.Xi LatticeDag.Ordered XuGap.ActualFiniteSU2OverlapU01
namespace ExactContacts

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
theorem screen_plus (p : 0 < n) : screen n plusRaw = plusRaw :=
  screen_fixed (short_le (by decide : 6 ≤ 13) LatticeDag.NameList.plusRaw_dim.1)
    LatticeDag.NameList.plusRaw_dim.1 (by omega)

theorem plus_site {a : ℝ} (ha : 0 < a) (he : Even n) (U : Config n) (x : Site n) :
    order (polyAt a U x plusRaw) =
      polyAt a U x plusRaw - (3 * ((a ^ (-3 : ℝ) : ℝ) : ℂ)) • (1 : Obs n) := by
  rw [screen_site he U x ha (screen_plus (Nat.pos_of_ne_zero (NeZero.ne n))),
    plain_plus ha,plus_unit ha,neg_mul,neg_smul,sub_eq_add_neg]

theorem plus_periodic {a : ℝ} (ha : 0 < a) (he : Even n) (U : Config n) (y : Site (2*n)) :
    order (Magnetic.polyAt a U y plusRaw) =
      Magnetic.polyAt a U y plusRaw - (3 * ((a ^ (-3 : ℝ) : ℝ) : ℂ)) • (1 : Obs n) := by
  rw [Cover.periodic_site he U y ha (screen_plus (Nat.pos_of_ne_zero (NeZero.ne n))),
    plain_plus ha,plus_unit ha,neg_mul,neg_smul,sub_eq_add_neg]

variable {tr : Trajectory}

def plusNumber (tr : Trajectory) (i N : ℕ) (Z : ℂ) (f : Test) : ℂ :=
  Z * ∑ x, (tr.a N ^ 4 : ℂ) * (f (tr.pos i N x) * (3 * ((tr.a N ^ (-3 : ℝ) : ℝ) : ℂ)))

theorem plus_number_simple (i N : ℕ) (Z : ℂ) (f : Test) :
    plusNumber tr i N Z f = 3 * Z * (tr.a N : ℂ) * ∑ x, f (tr.pos i N x) := by
  have e : (tr.a N : ℂ)^4 * ((tr.a N ^ (-3 : ℝ) : ℝ) : ℂ) = (tr.a N : ℂ) := by
    rw [Real.rpow_neg (tr.a_pos N).le,show (3 : ℝ) = (3 : ℕ) by norm_num,Real.rpow_natCast,
      Complex.ofReal_inv,Complex.ofReal_pow]
    have z := Complex.ofReal_ne_zero.mpr (tr.a_pos N).ne'
    field_simp
    ring
  unfold plusNumber
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  linear_combination 3 * Z * f (tr.pos i N x) * e

theorem plus_sum (i N : ℕ) (Z : ℂ) (f : Test) (U : Config (tr.size i N)) :
    order (Z • ∑ x, (tr.a N ^ 4 : ℂ) • f (tr.pos i N x) •
      polyAt (tr.a N) U x plusRaw) =
    (Z • ∑ x, (tr.a N ^ 4 : ℂ) • f (tr.pos i N x) •
      polyAt (tr.a N) U x plusRaw) - plusNumber tr i N Z f • (1 : Obs (tr.size i N)) := by
  simp only [map_smul,map_sum,plus_site (tr.a_pos N) (tr.lattice i N).even,smul_sub,
    Finset.sum_sub_distrib,plusNumber,mul_smul,Finset.sum_smul]

end ExactContacts
