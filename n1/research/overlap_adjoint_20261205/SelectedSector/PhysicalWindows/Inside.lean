import PhysicalWindows.Tree

/-! The internal tree walk closes at the same root. The generated axial telescope therefore controls the edge without a crossing row. -/
namespace XuGap.PhysicalWindows
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualNativeAdditiveAxialCurl851
  ActualNativeSignedRootedPredictor851 ActualNativeLocalGapRow851 ActualNativeFlatPatchGap851
  ActualNativeAxialWitnessGenerator851 ActualNativeGeneratedFlatGap851
open Sprint19 ActualFullGramEnergy851
variable {n : ℕ} [NeZero n] {B Kf Kc Kt : ℕ} {I F : Type}

def insideReads (root : Site n) (e : Link n) (p q : List Step) :=
  (pathReads root (walk e p q)).toFinset

theorem internal {active : Finset (Coordinate n)} (hn : 1 < n) (base root : Site n)
    (e : Link n) (p q : List Step)
    (hp : endSigned root p = e.1) (hq : endSigned (advance e.1 e.2) q = root)
    (ha : off active root p) (hb : off active (advance e.1 e.2) q)
    (ht : (walk e p q).length ≤ Kt)
    (hl : lifted base (insideReads root e p q) B)
    (u : Coordinate n → ℝ) (c : Fin 3) :
    let a := slice active u c
    let P := axialPatchCurls base (insideReads root e p q)
    (a e)^2 ≤ 2*(0:ℝ)^2 + 2*(expense B Kf Kc Kt)^2 * curlEnergy a P := by
  intro a P
  let R := insideReads root e p q
  let v := axialPotential a base
  have h := generateAxialWitness a base R B hn hl
  have hm := Real.sqrt_nonneg (curlEnergy a P)
  have hw : PathIn R Kt root (walk e p q) :=
    ⟨ht,fun f hf => List.mem_toFinset.mpr hf⟩
  have k := pathBound R Kt (subC a (gradient v)) root (walk e p q)
      (((4*B:ℕ):ℝ)*Real.sqrt (curlEnergy a P)) (by positivity)
      (patchResidual_bound a v base R P _ h) hw
  refine localSquare (by unfold expense; positivity) (curlEnergy_nonneg a P) ?_
  rw [abs_zero,zero_add,insideTreeResidual a v root e p q hp hq (ha.zero u c) (hb.zero u c)]
  refine k.trans ?_
  unfold expense
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by linarith [(Nat.cast_nonneg (α := ℝ) Kf),(Nat.cast_nonneg (α := ℝ) Kc)])
    (by positivity)) hm

end
end XuGap.PhysicalWindows
#print axioms XuGap.PhysicalWindows.insideReads
#print axioms XuGap.PhysicalWindows.internal
