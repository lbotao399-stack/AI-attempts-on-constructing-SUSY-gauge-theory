import ActualPaperSmoothRoofIdentity432
set_option autoImplicit false
namespace Paper
open YM YM.CF YM.CF.Cube YM.CF.Skye YM.Lattice YM.Wilson YM.WilsonStartup Matrix
open scoped Classical BigOperators ContDiff Matrix.Norms.L2Operator
noncomputable section
set_option maxHeartbeats 600000
/-! Exact source-prefix of original Paper/Target.lean IsCutoff.
Only declaration name and the definitionally identical target SU2 alias
are changed. This is a light prefix receipt, NOT an original-name coimport.
Original prefix SHA256: a2240f4fa251c1662423f73a13a36f1bd6151948e35260bf3facbcf8e17df607 -/
structure ActualPaperIsCutoffPrefix432 (c : TargetMatrixSU2 → ℝ) : Prop where
  smooth : ∃ k : ℝ → ℝ, ContDiff ℝ ∞ k ∧ ∀ g, c g = k (trace g.val).re
  nonneg : ∀ g, 0 ≤ c g
  one : 0 < c 1
  small : ∀ g, c g ≠ 0 → ‖g.val - 1‖ ≤ 1/1000
theorem actualPaperSmoothRadiusCutoffPrefix432(r:ℝ)(hr:0<r)(hcap:r≤1/1000):
    ActualPaperIsCutoffPrefix432 (actualPaperSmoothRadiusCutoff432 r):=by
  refine ⟨⟨actualPaperSmoothRadiusK432 r,actualPaperSmoothRadiusDiff432 r,fun _=>rfl⟩,
    fun g=>(actualPaperSmoothRadiusRange432 r g).1,?_,
    fun g h=>(actualPaperSmoothRadiusTargetNorm432 hr g h).le.trans hcap⟩
  rw [actualPaperSmoothRadiusOne432 hr]
  norm_num
/-- All actual original cutoff fields together with literal physical
Roof equality before the period or UV threshold. -/
theorem actualPaperSmoothRoofTargetPrefix432(k:ℝ)(hk:0<k):
    ∃r:ℝ,0<r∧r≤k∧ActualPaperIsCutoffPrefix432 (actualPaperSmoothRadiusCutoff432 r)∧
    ∀(N:Side)(e:ℝ)(n:ℕ)(T:Orbit N→Pane N)(hT:Roof N k e n T)(V:Orbit N),
      (∏p:Cell (More N),actualPaperNativeFaceCutoff432 r V.1 p)≠0→T V=V.1∧Guard V.1 e:=by
  obtain ⟨r,hr,hcap,hrk,hT⟩:=actualPaperSmoothRoofUniformRadius432 k hk
  exact ⟨r,hr,hrk,actualPaperSmoothRadiusCutoffPrefix432 r hr hcap,hT⟩
end
end Paper
#print axioms Paper.actualPaperSmoothRadiusCutoffPrefix432
#print axioms Paper.actualPaperSmoothRoofTargetPrefix432
