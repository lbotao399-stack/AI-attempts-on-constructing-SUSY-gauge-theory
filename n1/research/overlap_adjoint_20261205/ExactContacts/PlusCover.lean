import ExactContacts.PlusAt

/-! # The smeared magnetic bilinear with the original A contact -/

noncomputable section
open GoT LatticeGap LatticeGap.Xi LatticeDag.Ordered XuGap.ActualFiniteSU2OverlapU01
namespace ExactContacts.Box

variable {tr : Trajectory} (b : Box tr)

def plus (N : ℕ) (f : Test) (U : Config (b.lattice N).n) : Obs (b.lattice N).n :=
  ∑ y, (tr.a N ^ 4 : ℂ) • f (Cover.point (tr.a N) y) •
    Magnetic.polyAt (tr.a N) U y plusRaw

theorem plus_cover (i N : ℕ) (Z : ℂ) (f : Test) (U : Config (b.lattice N).n)
    (h : 2*b.d ≤ tr.side i) (p : ∀ x ∈ tsupport f, ∀ μ, |x μ| < b.d) :
    Z • b.plus N f U - algebraMap ℂ _ (plusNumber tr i N Z f) =
      Z • order (b.plus N f U) := by
  let F : E4 → ℂ := fun x => (tr.a N ^ 4 : ℂ) * (f x * (3 * ((tr.a N ^ (-3 : ℝ) : ℝ) : ℂ)))
  have t : plusNumber tr i N Z f =
      Z * ∑ y : Site (2*(b.lattice N).n), F (Cover.point (tr.a N) y) := by
    rw [Cover.sums b h N F (fun x q => p x (subset_tsupport f (fun a => q (by simp [F,a]))))]
    rfl
  rw [t,Algebra.algebraMap_eq_smul_one]
  simp only [plus,map_sum,map_smul,plus_periodic (tr.a_pos N) (b.lattice N).even,
    smul_sub,Finset.sum_sub_distrib,F,mul_smul,Finset.sum_smul]

def pair (β : ℝ) (N : ℕ) (f g : Test) : ℂ :=
  Magnetic.expect β 0 fun U => order (b.plus N f U) * order (b.plus N g U)

theorem pair_scale (β : ℝ) (N : ℕ) (f g : Test) (Z : ℂ) :
    (Magnetic.expect β 0 fun U => (Z • order (b.plus N f U)) * (Z • order (b.plus N g U))) =
      Z^2 * b.pair β N f g := by
  simp only [pair,Magnetic.expect,Magnetic.integral,smul_mul_smul_comm,map_smul,
    smul_eq_mul,sq,← mul_div_assoc,mul_left_comm _ (Z * Z),MeasureTheory.integral_const_mul]

end ExactContacts.Box
