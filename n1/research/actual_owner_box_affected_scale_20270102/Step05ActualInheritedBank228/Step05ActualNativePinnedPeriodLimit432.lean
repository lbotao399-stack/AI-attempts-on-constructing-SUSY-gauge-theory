import Step05ActualNativeWeightedPinnedCoverLimit432

/-! Keep the exact first fixed lifted slot in the finite periodic
physical coefficient and in its limiting array. Actual noalias
at that fixed label, not a global noalias assumption, pays the
indicator in the limit. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open Filter
open scoped BigOperators Topology

theorem rawTopNativePinnedPeriodLimit432{k:ℕ}(ρ C:ℝ)(hρ:0<ρ)
    (s:Fin k)(q0:RawTopNativeLiftedJetSlot432)
    (F:∀n:ℕ,(Fin k→RawTopNativePhysicalJetSlot432 (n+1))→ℝ)
    (K:(Fin k→RawTopNativeLiftedJetSlot432)→ℝ)
    (hF:∀n:ℕ,letI:NeZero (n+1):=⟨Nat.succ_ne_zero _⟩
      ∑q:Fin k→RawTopNativePhysicalJetSlot432 (n+1),
        rawTopNativePhysicalRelativeWeight432 ρ q* |if q s=rawTopNativePeriodizeLiftJet432 q0 then F n q else 0|≤C)
    (hLim:∀z,Tendsto (fun n:ℕ=>letI:NeZero (n+1):=⟨Nat.succ_ne_zero _⟩
      F n (rawTopNativePeriodizedNumberedLabels432 k (n+1) z)) atTop (𝓝 (K z))):
    Summable (fun z=>Real.exp (ρ/4*rawTopNativeLiftedRelativeLength432 z)* |if z s=q0 then K z else 0|)∧
    (∑'z,Real.exp (ρ/4*rawTopNativeLiftedRelativeLength432 z)* |if z s=q0 then K z else 0|)≤C:=by
  classical
  let f:=fun n (q:Fin k→RawTopNativePhysicalJetSlot432 (n+1))=>letI:NeZero (n+1):=⟨Nat.succ_ne_zero n⟩
    if q s=rawTopNativePeriodizeLiftJet432 q0 then F n q else 0
  let g:=fun z:Fin k→RawTopNativeLiftedJetSlot432=>if z s=q0 then K z else 0
  refine rawTopNativeWeightedPinnedCoverLimit432 ρ C hρ f g hF ?_
  intro z
  obtain ⟨P,hP⟩:=rawTopNativeLiftedCoordinateListBound432 [(z s).1.1,q0.1.1]
  have hz:∀i,|(z s).1.1 i|≤(P:ℤ):=hP _ (by simp)
  have hq:∀i,|q0.1.1 i|≤(P:ℤ):=hP _ (by simp)
  have he:∀ᶠ n:ℕ in atTop,
      (letI:NeZero (n+1):=⟨Nat.succ_ne_zero n⟩
       rawTopNativePeriodizeLiftJet432 (n:=n+1) (z s)=rawTopNativePeriodizeLiftJet432 (n:=n+1) q0)↔z s=q0:=by
    filter_upwards [eventually_ge_atTop (2*P)] with n hn
    letI:NeZero (n+1):=⟨Nat.succ_ne_zero n⟩
    exact rawTopNativeLiftJetNoAlias432 P (by omega) (z s) q0 hz hq
  by_cases h:z s=q0
  · have hSame:∀ᶠ n in atTop,(letI:NeZero (n+1):=⟨Nat.succ_ne_zero n⟩
        f n (rawTopNativePeriodizedNumberedLabels432 k (n+1) z))=
        (letI:NeZero (n+1):=⟨Nat.succ_ne_zero n⟩
        F n (rawTopNativePeriodizedNumberedLabels432 k (n+1) z)):=by
      filter_upwards [he] with n hn
      letI:NeZero (n+1):=⟨Nat.succ_ne_zero n⟩
      unfold f rawTopNativePeriodizedNumberedLabels432
      rw [if_pos (hn.mpr h)]
    simpa [g,h] using Tendsto.congr' (hSame.mono (fun _ hp=>hp.symm)) (hLim z)
  · have hZero:∀ᶠ n in atTop,(letI:NeZero (n+1):=⟨Nat.succ_ne_zero n⟩
        f n (rawTopNativePeriodizedNumberedLabels432 k (n+1) z))=0:=by
      filter_upwards [he] with n hn
      letI:NeZero (n+1):=⟨Nat.succ_ne_zero n⟩
      unfold f rawTopNativePeriodizedNumberedLabels432
      rw [if_neg (fun hh=>h (hn.mp hh))]
    simpa [g,h] using Tendsto.congr' (hZero.mono (fun _ hp=>hp.symm)) tendsto_const_nhds

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativePinnedPeriodLimit432
