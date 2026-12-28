import XuGap.RecoveredWord
import XuGap.UnitTurn
import XuGap.SliceAlgebra

/-!
# Sums and scalar factors in logarithmic coordinates
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : JointSpectrum H) {b c : ℝ} {m n : ℕ}
variable {S} {M : ℝ → ℝ → H →L[ℂ] H} {T : ℝ}

variable {N : ℝ → ℝ → H →L[ℂ] H} (a : AnnularCuts S M)

theorem CoherentSlice.scale {D : ℝ → H →L[ℂ] H} {e : GapScale}
    (h : CoherentSlice S e D) (z : ℂ) : CoherentSlice S e (z • D) := by
  intro c d hc hd
  simp only [Pi.smul_apply,compressed,mul_smul_comm,smul_mul_assoc]
  exact congrArg (z • ·) (h hc hd)

include a in
theorem AnnularCuts.plus (d : AnnularCuts S N) :
    AnnularCuts S (fun c t => M c t + N c t) := by
  refine ⟨fun c hc => (a.cont c hc).add (d.cont c hc),fun T hT => ?_⟩
  obtain ⟨m,K,w⟩ := a.bounds T hT
  obtain ⟨n,U,v⟩ := d.bounds T hT
  refine ⟨max m n,K+U,fun t ht => ?_⟩
  exact ⟨CoherentSlice.add (w t ht).1 (v t ht).1,(w t ht).2.add (v t ht).2⟩

include a in
theorem AnnularCuts.scale (f : ℝ → ℂ) (hf : Continuous f) (h : ∀ t, 0 ≤ t → ‖f (-t)‖ ≤ 1) :
    AnnularCuts S (fun c t => f t • M c t) := by
  refine ⟨fun c hc => hf.smul (a.cont c hc),fun T hT => ?_⟩
  obtain ⟨m,K,w⟩ := a.bounds T hT
  refine ⟨m,K,fun t ht => ?_⟩
  obtain ⟨r,g⟩ := w t ht
  exact ⟨r.scale _,(g.scale _).enlarge le_rfl
    (mul_le_of_le_one_left g.nonneg (h t ht.1))⟩

include a in
theorem AnnularCuts.minus (d : AnnularCuts S N) :
    AnnularCuts S (fun c t => M c t - N c t) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using
    a.plus (d.scale (fun _ => -1) continuous_const (by simp))

include a in
theorem AnnularCuts.radius : AnnularCuts S (fun c t => (Real.exp t : ℂ) • M c t) := by
  apply a.scale _ (Complex.continuous_ofReal.comp Real.continuous_exp)
  intro t ht
  rw [Function.comp_apply,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_one_iff]
  exact neg_nonpos.mpr ht

#print axioms XuGap.CoherentSlice.scale
#print axioms XuGap.AnnularCuts.plus
#print axioms XuGap.AnnularCuts.scale
#print axioms XuGap.AnnularCuts.minus
#print axioms XuGap.AnnularCuts.radius

end XuGap
