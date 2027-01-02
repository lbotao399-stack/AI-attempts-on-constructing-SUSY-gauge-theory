import XuGap.ActualU2FlatKinetic

/-!
# Integral four-AP shifts give an exponential flat determinant anchor
-/

noncomputable section
open scoped ComplexConjugate
open Filter Topology Set Metric
namespace ExactContacts.Radial

open scoped Matrix Matrix.L2OpNorm ComplexOrder
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2GaugeMass
open XuGap.ActualU2FlatKinetic XuGap.ActualU1WilsonFrameU01
open XuGap.ActualU1AdjointAlgebraU01
variable {n : ℕ} [NeZero n]

theorem integral_det {I : Type} [DecidableEq I] [Fintype I]
    (A : Matrix I I ℂ) (h : IsUnit A) (a : ∀ i j, ∃ z : ℤ, A i j = z) : 1 ≤ ‖A.det‖ := by
  choose Z e using a
  have t : (Int.castRingHom ℂ).mapMatrix (Z : Matrix I I ℤ) = A := Matrix.ext
    fun i j => (e i j).symm
  have p := RingHom.map_det (Int.castRingHom ℂ) (Z : Matrix I I ℤ)
  rw [t] at p
  have q : Matrix.det (Z : Matrix I I ℤ) ≠ 0 := by
    intro u
    rw [u,map_zero] at p
    exact ((Matrix.isUnit_iff_isUnit_det A).mp h).ne_zero p.symm
  rw [←p,Int.coe_castRingHom,Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs q

theorem integral_shift (μ : Fin 4) (i j : Slot n) :
    ∃ z : ℤ, shift (identityConfig n) μ i j = z := by
  rw [shift]
  split
  · have a : (adjColor (identityConfig n (i.1,μ)) i.2.2 j.2.2 : ℂ) =
        (1 : Matrix (Fin 3) (Fin 3) ℂ) i.2.2 j.2.2 := congrFun (congrFun adjoint_one _) _
    rw [a,Matrix.one_apply,spinSeam]
    split_ifs
    · exact ⟨-1, by norm_num⟩
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    exact ⟨0, by simp⟩
  exact ⟨0,by simp⟩

theorem integral_diff (g : Geometry) (μ : Fin 4) :
    (1/2:ℝ) ^ Fintype.card (Slot g.n) ≤ ‖((flatFrame g.n).diff μ).det‖ := by
  let D := (flatFrame g.n).diff μ
  have r : (2:ℂ) • D = shift (identityConfig g.n) μ - star (shift (identityConfig g.n) μ) := by
    unfold D XuGap.ActualU1WilsonGapAlgebraU01.WilsonFrame.diff
    rw [smul_smul,show (2:ℂ)*(1/2)=1 by norm_num,one_smul]
    rfl
  have t : IsUnit ((2:ℂ) • D) := by
    rw [Matrix.isUnit_iff_isUnit_det,Matrix.det_smul]
    exact (isUnit_iff_ne_zero.mpr (by norm_num : (2:ℂ) ≠ 0)).pow _ |>.mul
      ((Matrix.isUnit_iff_isUnit_det D).mp (flat_diff_unit g μ))
  have k : 1 ≤ ‖((2:ℂ) • D).det‖ := by
    apply integral_det _ t
    intro i j
    obtain ⟨m,e⟩ := integral_shift μ i j
    obtain ⟨l,f⟩ := integral_shift μ j i
    refine ⟨m-l,?_⟩
    rw [r,Matrix.sub_apply,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,e,f]
    simp
  rw [Matrix.det_smul,norm_mul,norm_pow,Complex.norm_ofNat] at k
  rw [div_pow,one_pow]
  exact (div_le_iff₀' (by positivity)).mpr k

end ExactContacts.Radial
