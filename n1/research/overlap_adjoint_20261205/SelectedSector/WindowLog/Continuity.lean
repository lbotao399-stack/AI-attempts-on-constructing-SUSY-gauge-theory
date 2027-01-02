import WindowLog.Bounds

/-! Each principal resolvent is continuous along the nonnegative ray. Use the fixed decision roster throughout. -/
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
open WindowJets (factor factor_pos factor_le)
variable {B : ℝ}

omit [Fintype G] in
theorem column_cont (p : A.PosDef) (O : NativeWindowRoster G) :
    Continuous (fun u : Ioi (0:ℝ) => actualRtilde A O u) := by
  refine continuous_matrix fun i j => ?_
  by_cases e : i ∈ O.patch j
  · have h := patch_pos p O j
    have k : (fun u : Ioi (0:ℝ) => actualRtilde A O u i j) =
        fun u : Ioi (0:ℝ) => reading h.1 (fun x => (x+(u:ℝ))⁻¹) ⟨i,e⟩ (O.index j) := by
      funext u
      rw [actualRtilde,dif_pos e,patch_shift,reading_inverse h u.property.le]
    rw [k]
    simp_rw [entries]
    refine continuous_finsetSum _ (fun a _ => continuous_const.mul ?_)
    exact (continuous_const.add continuous_subtype_val).inv₀ fun u =>
      (add_pos (h.eigenvalues_pos a) u.property).ne'
  simp only [actualRtilde,dif_neg e]
  exact continuous_const

theorem term_cont (p : A.PosDef) (O : NativeWindowRoster G) (i : G) (n : ℕ) :
    ContinuousOn (term A O i n) (Ioi 0) := by
  have c := column_cont p O
  have e : Continuous (fun u : Ioi (0:ℝ) => actualDefect A O u) :=
    ((continuous_const.add (continuous_subtype_val.smul continuous_const)).mul c).sub continuous_const
  exact continuousOn_iff_continuous_restrict.mpr ((c.mul (e.neg.pow (n+1))).matrix_elem i i)

end
end XuGap.WindowLog
#print axioms XuGap.WindowLog.column_cont
#print axioms XuGap.WindowLog.term_cont
