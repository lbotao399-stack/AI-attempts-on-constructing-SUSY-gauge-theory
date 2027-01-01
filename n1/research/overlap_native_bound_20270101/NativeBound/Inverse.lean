import NativeBound.Step

/-! Use only the requested weights even when the recorded path tested more pivots. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
open LatticeGap (Raw Label)
open LatticeCharacter LevelFlow
open LatticeGap (Trajectory Renormalization)
open LatticeDag.OneMap OrderedIndex
open NativeFlow
namespace NativeBound

variable {tr : Trajectory} {s N r q t d i : ℕ} {w : Width}
variable {S : Layer LevelFlow.Field d} {C : ℝ}

theorem restricted (S : Layer LevelFlow.Field d) : S.tests.works S.incoming d :=
  fun k h => S.pivots k (h.trans_le S.fits)

theorem inverse_at (S : Layer LevelFlow.Field d) (x : Rows LevelFlow.Field Unit d) :
    (S.matrix Unit).symm x = forward S.tests S.incoming (restricted S) le_rfl S.ratio Unit x := by
  apply (S.matrix Unit).injective
  rw [LinearEquiv.apply_symm_apply]
  exact ((down S.tests S.incoming (restricted S) (le_refl d) S.ratio_ne Unit).apply_symm_apply x).symm

theorem Local.cost (p : Local S C) (e : S.spacing = mesh tr s / mesh tr (s+1))
    (z : S.ratio = radius tr w (s+1) / radius tr w s)
    (l : 1 ≤ ratioAt tr s) (m : w.b s ≤ w.b (s+1)) (x : Rows LevelFlow.Field Unit d) :
    ‖(S.matrix Unit).symm x‖ ≤
      ratioAt tr s ^ ((d:ℝ)/2) * (2 * C * ‖x‖) := by
  obtain ⟨ε,H,f,r,c,k⟩ := p
  rw [mesh_cost e] at f
  have a : 1 ≤ Real.sqrt (ratioAt tr s) := by simpa using Real.sqrt_le_sqrt l
  have b : (Real.sqrt (ratioAt tr s) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le a).ne'
  rw [inverse_at,← half_eq]
  refine f.cost r c k (fun n _ _ => pow_ne_zero n b) a ?_ S.ratio_ne ?_ (restricted S) le_rfl x
  · intro n _ _
    rw [norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  · rw [z,Real.sq_sqrt (ratio_pos _ _).le]
    exact width_cost m

end NativeBound

#print axioms NativeBound.restricted
#print axioms NativeBound.inverse_at
#print axioms NativeBound.Local.cost
