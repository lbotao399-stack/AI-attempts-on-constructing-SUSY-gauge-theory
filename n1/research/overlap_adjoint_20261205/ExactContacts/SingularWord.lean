import ExactContacts.Entire
import Mathlib.LinearAlgebra.SymplecticGroup

/-!
# The bordered identity for every skew matrix of even order
-/

noncomputable section
open scoped Matrix ComplexConjugate Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.WardGram
open Filter Topology

namespace ExactContacts.Majorana

variable {N k : ℕ} [NeZero N]

omit [NeZero N] in
theorem skew_reference (e : Even N) : ∃ J : Kernel N, Skew J ∧ J.det ≠ 0 := by
  obtain ⟨r,rfl⟩ := e
  let f : Fin (r+r) ≃ Fin r ⊕ Fin r := finSumFinEquiv.symm
  let J := Matrix.J (Fin r) ℂ
  refine ⟨J.submatrix f f,fun i j => ?_,?_⟩
  · exact congrFun (congrFun (Matrix.J_transpose (Fin r) ℂ) (f i)) (f j)
  rw [Matrix.det_submatrix_equiv_self]
  exact left_ne_zero_of_mul_eq_one (Matrix.J_det_mul_J_det (Fin r) ℂ)

omit [NeZero N] in
theorem nonsingular_near {A : ℂ → Kernel N}
    (h : ∀ i j, Differentiable ℂ fun z => A z i j) (v : (A 1).det ≠ 0) :
    ∀ᶠ z in 𝓝[≠] (0:ℂ), IsUnit (A z) := by
  have a := (det_entire h).differentiableOn.analyticOnNhd isOpen_univ
  rcases (a 0 (Set.mem_univ _)).eventually_eq_zero_or_eventually_ne_zero with t|t
  · exact (v (a.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ 0) t (Set.mem_univ 1))).elim
  exact t.mono fun z d => (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr d)

theorem all_ranks (e : Even N) {A : Kernel N} (s : Skew A) (f : Rows N k) :
    orderedWord N k A f ^ 2 = (border A f).det := by
  obtain ⟨J,h,v⟩ := skew_reference e
  let L (z : ℂ) := A + z • (J-A)
  have d (i j : Fin N) : Differentiable ℂ fun z => L z i j := by
    simp only [L,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    fun_prop
  have a : (L 1).det ≠ 0 := by simpa [L] using v
  have b : Continuous fun z => (border (L z) f).det := by
    apply Continuous.matrix_det
    apply continuous_matrix
    rintro (i|i) (j|j)
    · exact (d i j).continuous
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
  have u : ∀ z : ℂ, Skew (L z) := by
    intro z i j
    simp only [L,Matrix.add_apply,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul,h i j,s i j]
    ring
  have l := ((word_entire d f).continuous.pow 2).tendsto (0:ℂ)
  have r := b.tendsto (0:ℂ)
  have t := tendsto_nhds_unique ((l.mono_left (nhdsWithin_le_nhds
    (s:={(0:ℂ)}ᶜ))).congr' ((nonsingular_near d a).mono
      fun z p => rows_border (L z) f e (u z) p)) (r.mono_left nhdsWithin_le_nhds)
  simpa only [L,zero_smul,add_zero] using t

end ExactContacts.Majorana
