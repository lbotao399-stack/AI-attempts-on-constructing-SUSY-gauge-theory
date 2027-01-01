import ActualOldNativeCutUncutLiftDifference432
import ActualOldNativeAdjointEntryAbsCore432

/-! A literal retained transported row difference from its own
uncut flat coefficient. Short path needs only actual local weak
entry comparison; long labels use compact adjoint bound, even
offcap, and the omitted tail uses no curved replacement. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open XuGap.ActualNativeSignedPathStokes948
open XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix

theorem actualOldNativeGaugeEntryAbs432 {n:ℕ}[NeZero n](U:Config n)(x:Site n)(p:List Step)(a b:Fin 3):
    |gaugeTransportEntry U x p a b|≤1:=by
  unfold gaugeTransportEntry
  exact actualOldNativeAdjointEntryAbs432 (signedTransport U x p) a b

def actualOldNativeWeakPathDiffPrice432 (c:LiftVector→ℝ)(route:LiftVector→List Step)
    (r:ℕ)(δ:ℝ)(z:LiftVector):ℝ:=
  |c z| * (if (route z).length≤r then 2*δ*(route z).length else 2)

theorem actualOldNativeWeakCutEntry432 {n:ℕ}[NeZero n](U:Config n)(x:Site n)
    (R r:ℕ)(hr:r≤R)(δ:ℝ)(hδ:0≤δ)
    (c:LiftVector→ℝ)(route:LiftVector→List Step)
    (hit:LiftVector→Prop)[DecidablePred hit](ca cb:Fin 3)
    (hRange:∀z,(route z).length≤R→∃u:Fin 4→Fin (2*R+1),boundedLiftVector R u=z)
    (hAbs:Summable (fun z=>|c z|))
    (hPrice:Summable (actualOldNativeWeakPathDiffPrice432 c route r δ))
    (hWeak:∀z,hit z→(route z).length≤r→
      |gaugeTransportEntry U x (route z) ca cb-(if ca=cb then 1 else 0)|≤2*δ*(route z).length):
    |(∑u:Fin 4→Fin (2*R+1),let z:=boundedLiftVector R u
      if (route z).length≤R∧hit z then
        c z*gaugeTransportEntry U x (route z) ca cb else 0)-
      ∑'z:LiftVector,if hit z then c z*(if ca=cb then 1 else 0) else 0|≤
      ∑'z:LiftVector,if hit z then actualOldNativeWeakPathDiffPrice432 c route r δ z else 0:=by
  classical
  let P:LiftVector→Prop:=fun z=>(route z).length≤R∧hit z
  let f:LiftVector→ℝ:=fun z=>c z*gaugeTransportEntry U x (route z) ca cb
  let g:LiftVector→ℝ:=fun z=>if hit z then c z*(if ca=cb then 1 else 0) else 0
  let b:LiftVector→ℝ:=fun z=>if hit z then actualOldNativeWeakPathDiffPrice432 c route r δ z else 0
  have hb0:∀z,0≤actualOldNativeWeakPathDiffPrice432 c route r δ z:=by
    intro z;unfold actualOldNativeWeakPathDiffPrice432;split <;> positivity
  have hb:Summable b:=Summable.of_nonneg_of_le (fun z=>by dsimp [b];by_cases h:hit z <;> simp [h,hb0])
    (fun z=>by dsimp [b];by_cases h:hit z <;> simp [h,hb0]) hPrice
  have hca:|(if ca=cb then (1:ℝ) else 0)|≤1:=by split <;> norm_num
  have hf:∀z, |f z|≤|c z|:=by
    intro z
    dsimp [f]
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (actualOldNativeGaugeEntryAbs432 U x (route z) ca cb) (abs_nonneg _)).trans_eq (by ring)
  have hg:∀z, |g z|≤|c z|:=by
    intro z
    dsimp [g]
    by_cases h:hit z
    · rw [if_pos h,abs_mul]
      exact (mul_le_mul_of_nonneg_left hca (abs_nonneg _)).trans_eq (by ring)
    · simp [h]
  have hbPos:∀z,0≤b z:=by
    intro z
    dsimp [b]
    by_cases h:hit z <;> simp [h,hb0]
  refine actualOldNativeCutUncutLiftDifference432 R f g (fun z=>|c z|) P
    (fun z hz=>hRange z hz.1) hAbs (fun _=>abs_nonneg _)
    hf hg b hb hbPos ?_
  intro z
  by_cases hh:hit z
  · unfold g b P f
    simp only [hh,and_true,if_true]
    by_cases hs:(route z).length≤r
    · rw [if_pos (hs.trans hr),←mul_sub,abs_mul]
      unfold actualOldNativeWeakPathDiffPrice432
      rw [if_pos hs]
      exact mul_le_mul_of_nonneg_left (hWeak z hh hs) (abs_nonneg _)
    · unfold actualOldNativeWeakPathDiffPrice432
      rw [if_neg hs]
      by_cases ht:(route z).length≤R
      · rw [if_pos ht,←mul_sub,abs_mul]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        exact (abs_sub _ _).trans (by linarith [actualOldNativeGaugeEntryAbs432 U x (route z) ca cb,hca])
      · rw [if_neg ht,abs_neg,abs_mul]
        exact mul_le_mul_of_nonneg_left (hca.trans (by norm_num)) (abs_nonneg _)
  · simp [P,g,b,hh]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeWeakCutEntry432
