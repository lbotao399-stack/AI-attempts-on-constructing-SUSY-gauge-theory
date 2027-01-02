import WindowLog.Neumann

/-! The two shift factors have an integrable product. Its integral is the spectral upper bound, with no volume factor. -/
namespace XuGap.WindowLog
noncomputable section
open scoped BigOperators

open ActualPrincipalGramSpectral851 ActualPhysicalWindowResidual851
open Matrix Filter Topology MeasureTheory
open scoped Matrix.Norms.Operator

variable {G : Type} [Fintype G] [DecidableEq G]
    {A C H U V : Matrix G G ℝ} {O : NativeWindowRoster G}
    {M a b q u : ℝ}

open Set
open WindowJets (factor)

theorem square (hM : 0 < M) :
    IntegrableOn (fun u => factor M u ^ 2) (Ioi 0) ∧
    (∫ u in Ioi 0, factor M u ^ 2) = M := by
  have e : Tendsto (fun u : ℝ => M+u) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_id
  have h : Tendsto (fun u => -(M^2)/(M+u)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := -(M^2))).div_atTop e
  have d (u : ℝ) (hu : u ∈ Ici (0:ℝ)) :
      HasDerivAt (fun w => -(M^2)/(M+w)) (factor M u ^ 2) u := by
    have : 0 ≤ u := hu
    refine ((hasDerivAt_const u (-(M^2))).div ((hasDerivAt_id' u).const_add M)
      (by positivity)).congr_deriv ?_
    rw [factor,div_pow]
    ring
  have i := integrableOn_Ioi_deriv_of_nonneg' d (fun u _ => sq_nonneg _) h
  refine ⟨i,?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' d i h]
  field_simp
  ring

theorem row_norm (A : Matrix G G ℝ) (ha : 0 ≤ a) (w : ∀ i, ∑ j, ‖A i j‖ ≤ a) :
    ‖A‖ ≤ a := by
  let y : NNReal := ⟨a,ha⟩
  rw [Matrix.linfty_opNorm_def]
  change _ ≤ (y:ℝ)
  refine NNReal.coe_le_coe.mpr (Finset.sup_le fun i _ => NNReal.coe_le_coe.mp ?_)
  rw [NNReal.coe_sum]
  exact w i

theorem entry_norm (A : Matrix G G ℝ) (i j : G) :
    ‖A i j‖ ≤ ‖A‖ := by
  rw [Matrix.linfty_opNorm_def]
  change (‖A i j‖₊ : ℝ) ≤ _
  refine NNReal.coe_le_coe.mpr (le_trans ?_ (Finset.le_sup
    (f := fun k => ∑ l, ‖A k l‖₊) (Finset.mem_univ i)))
  exact Finset.single_le_sum (f := fun k => ‖A i k‖₊) (fun _ _ => bot_le) (Finset.mem_univ j)

end
end XuGap.WindowLog
#print axioms XuGap.WindowLog.square
#print axioms XuGap.WindowLog.row_norm
#print axioms XuGap.WindowLog.entry_norm
