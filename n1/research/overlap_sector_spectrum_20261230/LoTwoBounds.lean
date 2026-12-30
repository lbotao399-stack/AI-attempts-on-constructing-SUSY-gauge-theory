import LoScalarClaim
import LoSeparate
import LoOrbit

/-!
# The two diagonal bounds control the norm of the mixed difference quotient
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory LorentzGerm LorentzFirst LorentzRaw
namespace LorentzScalar
variable {T : Theory} {W : Type} {P : Words T W} {K : ℝ → T.H →L[ℂ] T.H}
variable {w : W} {D : Set W}

def discrepancy (P : Words T W) (w : W) (s : ℝ) :=
  P.val (P.turn s w) - Complex.I • T.U.lor (boost s) (P.val w)

theorem norm_turn (m : Motions P) (f : Functional P K) (i : Positive P w)
    {s : ℝ} (j : Positive P (P.turn s w)) (k : Positive P (P.turn (s+s) w)) :
    ‖P.val (P.turn s w) - P.val w‖^2 =
      (P.kernel (P.mirror w) (P.turn (s+s) w)).re -
        2*(P.kernel (P.mirror w) (P.turn s w)).re +
        (P.kernel (P.mirror w) (P.turn 0 w)).re := by
  have z : Positive P (P.turn s (P.turn s w)) := by rw [m.turn_add];exact k
  have e := symmetry m f i j j z
  rw [m.turn_add] at e
  rw [m.turn_zero,← f.pair w _ i k,← f.pair w _ i j,← f.pair w _ i i,e,
    norm_sub_rev,norm_sub_sq (𝕜 := ℂ),norm_sq_eq_re_inner (𝕜 := ℂ),
    norm_sq_eq_re_inner (𝕜 := ℂ)]
  simp only [RCLike.re_to_complex]
  ring

theorem norm_boost (m : Motions P) (f : Functional P K) (i : Positive P w) (s : ℝ) :
    ‖T.U.lor (boost s) (P.val w) - P.val w‖^2 =
      2*(P.kernel (P.mirror w) (P.turn 0 w)).re -
        2*(⟪P.val w,T.U.lor (boost s) (P.val w)⟫_ℂ).re := by
  rw [m.turn_zero,← f.pair w _ i i,norm_sub_rev,norm_sub_sq (𝕜 := ℂ),
    LinearIsometryEquiv.norm_map,norm_sq_eq_re_inner (𝕜 := ℂ)]
  simp only [RCLike.re_to_complex]
  ring

theorem norm_bound (m : Motions P) (f : Functional P K) (d : Core P D) (j : w ∈ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ s : ℝ in 𝓝 0, ‖discrepancy P w s - discrepancy P w 0‖ ≤ C * ‖s‖ := by
  have i := d.positive _ j
  have r : Tendsto (fun s : ℝ => s+s) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_id'.add continuous_id').tendsto (0:ℝ)
  obtain ⟨C,p,b⟩ := d.bounds _ j
  refine ⟨C+C,by positivity,?_⟩
  filter_upwards [d.local_turn _ j,r.eventually (d.local_turn _ j),b] with s l q h
  have a : ‖P.val (P.turn s w) - P.val w‖ ≤ C * |s| := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),
      norm_turn m f i (d.positive _ l) (d.positive _ q)]
    exact h.1
  have g : ‖T.U.lor (boost s) (P.val w) - P.val w‖ ≤ C * |s| := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),norm_boost m f i]
    exact h.2
  have e : discrepancy P w s - discrepancy P w 0 =
      (P.val (P.turn s w) - P.val w) -
      Complex.I • (T.U.lor (boost s) (P.val w) - P.val w) := by
    simp only [discrepancy,m.turn_zero,boost_zero,map_one,smul_sub]
    change _ - (P.val w - Complex.I • P.val w) = _
    abel
  rw [e,Real.norm_eq_abs,add_mul]
  apply (norm_sub_le _ _).trans
  rw [norm_smul,Complex.norm_I,one_mul]
  exact add_le_add a g

#print axioms LorentzScalar.discrepancy
#print axioms LorentzScalar.norm_turn
#print axioms LorentzScalar.norm_boost
#print axioms LorentzScalar.norm_bound
end LorentzScalar
