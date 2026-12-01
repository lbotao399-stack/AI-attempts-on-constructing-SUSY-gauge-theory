import OctoberHessianLimit
import OctoberSU2Lie

set_option autoImplicit false
noncomputable section
namespace YM.OctoberShell
open Lattice RG Wilson Exterior Precision Stationary Next.Foundations
open scoped Topology BigOperators InnerProductSpace

/-- In the defining two-dimensional representation the three October
generators are orthonormal for the physical color metric. -/
theorem su2_casimir : SUtwo.casimir = 8 := by
  classical
  let w : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := ![OctoberSU2Lie.A, OctoberSU2Lie.B, OctoberSU2Lie.C]
  let v : Fin 3 → SUtwo.Color := fun i => SUtwo.projectColor (w i)
  have mat (i) : SUtwo.colorMat (v i) = w i := by
    apply SUtwo.colorMat_project_self
    fin_cases i
    · exact OctoberSU2Lie.a_in
    · exact OctoberSU2Lie.b_in
    · exact OctoberSU2Lie.c_in
  have gram (i j : Fin 3) : inner ℝ (v i) (v j) = if i=j then 1 else 0 := by
    have metric := SUtwo.trace_color (v i) (v j)
    rw [mat, mat, show (SUtwo.repDim : ℝ) = 2 by change ((2 : ℕ) : ℝ) = 2; norm_num] at metric
    have entry : -((w i)*(w j)).trace.re = 2 * (if i=j then (1:ℝ) else 0) := by
      fin_cases i <;> fin_cases j <;>
        norm_num [w, OctoberSU2Lie.A, OctoberSU2Lie.B, OctoberSU2Lie.C,
          Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im]
    exact mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) (metric.symm.trans entry)
  have orth : Orthonormal ℝ v := orthonormal_iff_ite.mpr gram
  have span : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    intro x _
    obtain ⟨a,b,c,expansion⟩ := OctoberSU2Lie.express (SUtwo.colorMat x) (SUtwo.colorMat_mem x)
    have hx : x = a • v 0 + b • v 1 + c • v 2 := by
      apply SUtwo.colorMat_injective
      simp only [map_add, map_smul, mat]
      exact expansion
    have mem (i : Fin 3) : v i ∈ Submodule.span ℝ (Set.range v) :=
      Submodule.subset_span (Set.mem_range_self i)
    rw [hx]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ a (mem 0))
      (Submodule.smul_mem _ b (mem 1))) (Submodule.smul_mem _ c (mem 2))
  let e := Module.Basis.mk orth.linearIndependent span
  have ev (i : Fin 3) : e i = v i := Module.Basis.mk_apply ..
  have bracket0 : SUtwo.ad (v 0) (v 0) = 0 := SUtwo.colorMat_injective (by
    rw [Gauge.colorMat_ad, sub_self, map_zero])
  have bracket1 : SUtwo.ad (v 0) (v 1) = (2:ℝ) • v 2 := by
    apply SUtwo.colorMat_injective
    rw [Gauge.colorMat_ad, map_smul, mat, mat, mat]
    exact OctoberSU2Lie.ab
  have bracket2 : SUtwo.ad (v 0) (v 2) = (-2:ℝ) • v 1 := by
    apply SUtwo.colorMat_injective
    rw [Gauge.colorMat_ad, map_smul, mat, mat, mat, neg_smul]
    change OctoberSU2Lie.A * OctoberSU2Lie.C - OctoberSU2Lie.C * OctoberSU2Lie.A =
      -((2:ℝ) • OctoberSU2Lie.B)
    rw [← OctoberSU2Lie.ca]
    unfold OctoberSU2Lie.comm
    abel
  have square (i : Fin 3) : (SUtwo.ad (v 0) * SUtwo.ad (v 0)) (e i) =
      (if i=0 then (0:ℝ) else -4) • e i := by
    rw [ev, Module.End.mul_apply]
    fin_cases i
    · change (SUtwo.ad (v 0)) ((SUtwo.ad (v 0)) (v 0)) = (0 : ℝ) • v 0
      rw [bracket0, map_zero, zero_smul]
    · change (SUtwo.ad (v 0)) ((SUtwo.ad (v 0)) (v 1)) = (-4 : ℝ) • v 1
      rw [bracket1, map_smul, bracket2, smul_smul]; norm_num
    · change (SUtwo.ad (v 0)) ((SUtwo.ad (v 0)) (v 2)) = (-4 : ℝ) • v 2
      rw [bracket2, map_smul, bracket1, smul_smul]; norm_num
  have trace : LinearMap.trace ℝ SUtwo.Color (SUtwo.ad (v 0) * SUtwo.ad (v 0)) = -8 := by
    rw [LinearMap.trace_eq_matrix_trace ℝ e]
    simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, square,
      map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul,
      mul_one]
    norm_num [Fin.sum_univ_three, show (2 : Fin 3) ≠ 0 by decide]
  have killing := Gauge.trace_adjoint OctoberSU2Lie.simple (v 0) (v 0)
  rw [trace, gram] at killing
  simpa using killing.symm

theorem su2_slope : SUtwo.slopeConstant = 11 / (3 * Real.pi^2) := by
  rw [Gauge.slopeConstant, su2_casimir]
  ring

/-- An inhabited Wilson starting action in the defining SU(2) representation.
For unit blocking penalty, zero inverse correction and smoothing index four,
the measured determinant slope is the stated number with no external inputs. -/
theorem su2_wilson_hessian_running :
    ∃ (p : Clip) (B : Bed) (R : PathData SUtwo) (N : Side → ℕ),
      Next.Free.Defined 1 0 (Next.Free.Train.top 4) B ∧ Attached B R ∧
      (∀ n : Side, ∀ d : ℕ, d ≤ 4 →
        SameJet d (fun x => mainTerm p R (represent (x : fieldDir SUtwo n 1)))
          (fun x => Wilson.energy (represent x))) ∧
      (∀ L, L.val ≤ N L) ∧ ∀ (L n : ℕ → Side) (b : ℕ → SUtwo.ColorIndex),
        Filter.Tendsto (fun i => (L i).val) Filter.atTop Filter.atTop →
        (∀ᶠ i in Filter.atTop, N (L i) ≤ (n i).val) →
        Filter.Tendsto (fun i => first_hessian_quotient (PoleTest p R (inch (L i)) (n:=n i)) (b i) /
          Real.log (L i).val) Filter.atTop (𝓝 (-(11 / (3 * Real.pi^2)))) := by
  obtain ⟨_,_,⟨p,clip⟩,startup⟩ := wilson_hessian_running SUtwo OctoberSU2Lie.simple
    1 0 zero_lt_one le_rfl 4 le_rfl
  obtain ⟨B,R,defined,attached,jets,N,large,limit⟩ := startup p clip
  exact ⟨p,B,R,N,defined,attached,jets,large,by simpa only [su2_slope] using limit⟩

#print axioms su2_casimir
#print axioms su2_slope
#print axioms su2_wilson_hessian_running
end YM.OctoberShell
