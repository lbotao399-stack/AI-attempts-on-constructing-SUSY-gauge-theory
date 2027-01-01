import WindowLog.Patch

/-! The diagonal spectral logarithm is a convex average of logarithms. Keep the sharp two-sided interval for each coordinate and for each three-color trace. -/
namespace XuGap.WindowLog
noncomputable section
open scoped BigOperators

open ActualPrincipalGramSpectral851 ActualPhysicalWindowResidual851
open Matrix Filter Topology MeasureTheory
open scoped Matrix.Norms.Operator

variable {G : Type} [Fintype G] [DecidableEq G]
    {A C H U V : Matrix G G ℝ} {O : NativeWindowRoster G}
    {M b q u : ℝ}
open Set
variable {μ : ℝ} (p : A.PosDef)
    (lo : (A-μ • (1 : Matrix G G ℝ)).PosSemidef)
    (hi : (M • (1 : Matrix G G ℝ)-A).PosSemidef)

include p lo hi in
theorem interval (k : G) : μ ≤ p.1.eigenvalues k ∧ p.1.eigenvalues k ≤ M := by
  let v := p.1.eigenvectorBasis k
  have hv : star (⇑v) ⬝ᵥ (⇑v) = 1 := by
    rw [dotProduct_comm,← EuclideanSpace.inner_eq_star_dotProduct]
    simp [inner_self_eq_norm_sq_to_K,v,p.1.eigenvectorBasis.orthonormal.1 k]
  have e : A *ᵥ ⇑v = (p.1.eigenvalues k) • ⇑v := p.1.mulVec_eigenvectorBasis k
  have h := lo.dotProduct_mulVec_nonneg (⇑v)
  have g := hi.dotProduct_mulVec_nonneg (⇑v)
  simp only [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,e,dotProduct_sub,
    dotProduct_smul,hv,smul_eq_mul,mul_one] at h g
  exact ⟨sub_nonneg.mp h,sub_nonneg.mp g⟩

theorem reading_mono (h : A.IsHermitian) (i : G) {f g : ℝ → ℝ}
    (e : ∀ k, f (h.eigenvalues k) ≤ g (h.eigenvalues k)) :
    reading h f i i ≤ reading h g i i := by
  rw [entries,entries]
  exact Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (e k) (mul_self_nonneg _))

theorem reading_diag (h : A.IsHermitian) (b : ℝ) (i : G) :
    reading h (fun _ => b) i i = b := by
  rw [reading_const,Matrix.smul_apply,Matrix.one_apply,if_pos rfl,smul_eq_mul,mul_one]

include p lo hi in
theorem log_bounds (hm : 0 < μ) (i : G) :
    Real.log μ ≤ reading p.1 Real.log i i ∧ reading p.1 Real.log i i ≤ Real.log M := by
  have a := reading_mono p.1 i (f := fun _ => Real.log μ) (g := Real.log)
    (fun k => Real.log_le_log hm (interval p lo hi k).1)
  have b := reading_mono p.1 i (f := Real.log) (g := fun _ => Real.log M)
    (fun k => Real.log_le_log (p.eigenvalues_pos k) (interval p lo hi k).2)
  rw [reading_diag] at a b
  exact ⟨a,b⟩

omit [Fintype G] in
include p lo hi in
theorem local_bounds (hm : 0 < μ) (O : NativeWindowRoster G) (i : G) :
    Real.log μ ≤ localLog p O i ∧ localLog p O i ≤ Real.log M := by
  have e := actualPrincipalBounds A (O.embed i) μ M lo hi
  exact log_bounds (patch_pos p O i) e.1 e.2 hm (O.index i)

open ActualFiniteSU2OverlapU01
open PhysicalWindows (Coordinate roster)

theorem trace_bounds {l m : ℕ} [NeZero l] [NeZero m] {r : ℝ}
    {Y : Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ} (hY : Y.PosDef)
    (low : (Y-μ • (1 : Matrix _ _ ℝ)).PosSemidef)
    (high : (M • (1 : Matrix _ _ ℝ)-Y).PosSemidef)
    (hm : 0 < μ) (hr : 0 ≤ r) (x : Link (l*m)) :
    3*Real.log μ ≤ patchTrace hY hr x ∧ patchTrace hY hr x ≤ 3*Real.log M := by
  have e (c : Fin 3) := local_bounds hY low high hm (roster l m r hr) (x,c)
  rw [patch_eq]
  constructor
  · simpa using Finset.sum_le_sum (s := Finset.univ) (fun c _ => (e c).1)
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun c _ => (e c).2)

end
end XuGap.WindowLog
#print axioms XuGap.WindowLog.interval
#print axioms XuGap.WindowLog.reading_mono
#print axioms XuGap.WindowLog.reading_diag
#print axioms XuGap.WindowLog.log_bounds
#print axioms XuGap.WindowLog.local_bounds
#print axioms XuGap.WindowLog.trace_bounds
