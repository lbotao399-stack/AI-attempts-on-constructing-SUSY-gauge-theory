import B7ActualOldFinePotentialRouteRadius432
import ActualOldRegisteredSelectorStructuralReads432
import OriginalActualRepairComponentField851
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! True original relaxed selector potential: only queries
with t exp(d/rsel)<2 can be nontrivial by the compact bound.
This gives explicit physical logarithmic radius including
every possible negative/pass face test, not selected
numerical support. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeFaceSelectorBall851
  XuGap.ActualNativeH2OwnerJoin851 XuGap.ActualNativeOwnerFineCount851
  XuGap.ActualRepairMarkComponents851 XuGap.ActualRepairMarkHaloLocality851
noncomputable section
variable {n:ℕ}[NeZero n]
variable (t rsel:ℝ)(ht:0<t)(hrsel:0<rsel)
variable (b:ℕ)(hb:rsel*Real.log (2/t)≤(b:ℝ))

theorem actualOldSelectorPotentialFaceRadius432(p q:RegisteredFace n)
    (hq:q∈actualOldSelectorPotentialFaces432 t rsel p):
    nativeSupDist (toNativeSite p.1) (toNativeSite q.1)≤b:=by
  classical
  have htest:= (Finset.mem_filter.mp (show q∈Finset.univ.filter
    (fun q=>t*Real.exp (registeredFaceDistance p q/rsel)<2) from hq)).2
  have h1:Real.exp (registeredFaceDistance p q/rsel)<2/t:=
    (lt_div_iff₀ ht).mpr (by simpa [mul_comm] using htest)
  have h2:registeredFaceDistance p q/rsel<Real.log (2/t):=
    (Real.lt_log_iff_exp_lt (by positivity)).mpr h1
  have h3:registeredFaceDistance p q<rsel*Real.log (2/t):=
    by simpa [mul_comm] using (div_lt_iff₀ hrsel).mp h2
  have hb':registeredFaceDistance p q≤(b:ℝ):=h3.le.trans hb
  unfold registeredFaceDistance at hb'
  rw [nativeSupSymm] at hb'
  exact_mod_cast hb'

theorem actualOldSelectorTestReadRadius432(p:RegisteredFace n)(e:Link n)
    (he:e∈actualOldSelectorTestReads432 t rsel p):
    nativeSupDist (toNativeSite p.1) (toNativeSite e.1)≤b+2∧
    nativeSupDist (toNativeSite p.1) (toNativeSite (advance e.1 e.2))≤b+2:=by
  obtain ⟨q,hq,hread⟩:=Finset.mem_biUnion.mp he
  have h1:=actualOldSelectorPotentialFaceRadius432 t rsel ht hrsel b hb p q hq
  have h2:=faceBondEndpoints q.1 (orderedFaceAxis q.2 0) (orderedFaceAxis q.2 1) e
    (show e∈faceBonds q.1 (orderedFaceAxis q.2 0) (orderedFaceAxis q.2 1) from hread)
  have h3:=nativeSupTriangle (toNativeSite p.1) (toNativeSite q.1) (toNativeSite e.1)
  have h4:=nativeSupTriangle (toNativeSite p.1) (toNativeSite q.1) (toNativeSite (advance e.1 e.2))
  exact ⟨by omega,by omega⟩

end
end Step17Source.Occupied.Marked
