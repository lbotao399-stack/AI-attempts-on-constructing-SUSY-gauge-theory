import ActualOldNativeCutLiftTsumEq432

/-! Exact cut/uncut decomposition on original signed lift labels;
absolute values before any infinite cancellation. For actual curved
rows the short coefficient difference is paid on its own route,
not from a global field bound. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix

theorem actualOldNativeCutUncutLiftDifference432(R:ℕ)(f g c:LiftVector→ℝ)
    (P:LiftVector→Prop)[DecidablePred P]
    (hP:∀z,P z→∃u:Fin 4→Fin (2*R+1),boundedLiftVector R u=z)
    (hC:Summable c)(hc:∀z,0≤c z)
    (hf:∀z,|f z|≤c z)(hg:∀z,|g z|≤c z)
    (b:LiftVector→ℝ)(hb:Summable b)(hb0:∀z,0≤b z)
    (hPrice:∀z,|if P z then f z-g z else -g z|≤b z):
    |(∑u:Fin 4→Fin (2*R+1),if P (boundedLiftVector R u) then f (boundedLiftVector R u) else 0)-
      ∑'z:LiftVector,g z|≤∑'z:LiftVector,b z:=by
  let d:LiftVector→ℝ:=fun z=>if P z then f z else 0
  have hD:Summable d:=Summable.of_norm_bounded hC (fun z=>by
    rw [Real.norm_eq_abs];unfold d;by_cases hz:P z
    · simpa [hz] using hf z
    · simpa [hz] using hc z)
  have hG:Summable g:=Summable.of_norm_bounded hC (fun z=>by simpa [Real.norm_eq_abs] using hg z)
  have hCut:(∑u:Fin 4→Fin (2*R+1),if P (boundedLiftVector R u) then f (boundedLiftVector R u) else 0)=
      ∑'z:LiftVector,d z:=(actualOldNativeCutLiftTsumEq432 R f P hP).symm
  rw [hCut,←hD.tsum_sub hG]
  have hAbs:Summable (fun z=>‖d z-g z‖):=Summable.of_nonneg_of_le (fun _=>norm_nonneg _)
    (fun z=>by
      rw [Real.norm_eq_abs];unfold d
      by_cases hz:P z <;> simpa [hz] using hPrice z) hb
  rw [←Real.norm_eq_abs]
  apply (norm_tsum_le_tsum_norm hAbs).trans
  exact hAbs.tsum_le_tsum (fun z=>by
    rw [Real.norm_eq_abs];unfold d
    by_cases hz:P z <;> simpa [hz] using hPrice z) hb

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCutUncutLiftDifference432
