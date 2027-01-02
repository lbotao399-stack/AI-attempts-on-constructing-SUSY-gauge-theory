import ActualOldNativeDirectAPWeakSlackCap432
import ActualOldNativeBareHTLineFullJet432
import ActualOldNativeFiniteOpLineJetPow432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators Matrix Matrix.Norms.L2Operator Topology
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
local instance : NormedAlgebra ℝ Mat2 := NormedAlgebra.restrictScalars ℝ ℂ Mat2
variable {n:ℕ}[NeZero n]
local notation "E" => (Link n×Fin 3→ℝ)
local notation "Uexp" => (fun (v:E) (e:Link n)=>actualFrameExpGroup (fun c=>v (e,c)))
theorem actualOldNativeBareCapLineDerivEq432(R:ℝ)
    (hCap:∀w:E,‖w‖<R→∀cut:NativeSite n,∀k:ℕ,
      actualOldNativeBareCutCappedPower432 cut (Uexp w) k=(actualOldNativeBareCutSlack432 cut (Uexp w))^k)
    (v u:E)(hv:‖v‖<R)(cut:NativeSite n)(k d:ℕ)(i j:Slot n):
    iteratedDeriv d (fun t:ℝ=>actualOldNativeBareCutCappedPower432 cut (Uexp (v+t•u)) k i j) 0=
      iteratedDeriv d (fun t:ℝ=>((actualOldNativeBareCutSlack432 cut (Uexp (v+t•u)))^k) i j) 0:=by
  apply Filter.EventuallyEq.iteratedDeriv_eq
  have hCont:Continuous (fun t:ℝ=>‖v+t•u‖):=by fun_prop
  have hNear:∀ᶠt:ℝ in 𝓝 0,‖v+t•u‖<R:=
    hCont.continuousAt.eventually (show ∀ᶠx:ℝ in 𝓝 (‖v+(0:ℝ)•u‖),x<R from
      Iio_mem_nhds (by simpa using hv))
  filter_upwards [hNear] with t ht
  exact congrFun (congrFun (hCap (v+t•u) ht cut k) i) j

theorem actualOldNativeBareCappedFullLineJet432 (R B C:ℝ)(hB:0<B)(hC:0<C)
    (hFrame:∀(v u:Fin 3→ℝ)(s:Bool),‖v‖≤R→‖u‖≤1→
      ‖deriv (fun t:ℝ=>if s then actualFrameExp (v+t•u) else star (actualFrameExp (v+t•u))) 0‖≤B ∧
      ‖iteratedDeriv 2 (fun t:ℝ=>if s then actualFrameExp (v+t•u) else star (actualFrameExp (v+t•u))) 0‖≤C)
    (hCap:∀w:E,‖w‖<R→∀cut:NativeSite n,∀k:ℕ,
      actualOldNativeBareCutCappedPower432 cut (Uexp w) k=(actualOldNativeBareCutSlack432 cut (Uexp w))^k)
    (v u:E)(hv:‖v‖<R)(hu:‖u‖≤1)(cut:NativeSite n)(k:ℕ):
    let K:=3*(4*(B+C+B^2))
    let D:=actualOldNativeSpinFiniteMass432 gradingSpin*(4*(K+actualOldNativeBareGammaMass432*K))
    let M:=actualOldNativeBareHMass432
    let Q:=1+actualOldNativeBareTMass432+2*M*D/256+(2*M*D+2*D^2)/256
    ActualOldNativeFiniteOpLineJetBound432 (fun t=>actualOldNativeBareCutCappedPower432 cut (Uexp (v+t•u)) k) 0
      (Q^k) ((k:ℝ)*Q^k) ((k:ℝ)^2*Q^k):=by
  let K:=3*(4*(B+C+B^2))
  let D:=actualOldNativeSpinFiniteMass432 gradingSpin*(4*(K+actualOldNativeBareGammaMass432*K))
  let M:=actualOldNativeBareHMass432
  let Q:=1+actualOldNativeBareTMass432+2*M*D/256+(2*M*D+2*D^2)/256
  have hT:ActualOldNativeFiniteOpLineJetBound432 (fun t=>actualOldNativeBareCutSlack432 cut (Uexp (v+t•u))) 0
      actualOldNativeBareTMass432 (2*M*D/256) ((2*M*D+2*D^2)/256):=
    actualOldNativeBareTLineFullJet432 R B C hB hC hFrame v u hv.le hu cut
  have hQ:0≤Q:=by dsimp [Q];linarith [hT.a_nonneg,hT.b_nonneg,hT.c_nonneg]
  have hT':ActualOldNativeFiniteOpLineJetBound432 (fun t=>actualOldNativeBareCutSlack432 cut (Uexp (v+t•u))) 0 Q Q Q:=
    hT.mono (by dsimp [Q];linarith [hT.b_nonneg,hT.c_nonneg])
      (by dsimp [Q];linarith [hT.a_nonneg,hT.c_nonneg]) (by dsimp [Q];linarith [hT.a_nonneg,hT.b_nonneg])
  have h:=actualOldNativeFiniteOpLineJetPow432 _ 0 Q hQ hT' k
  refine ⟨h.a_nonneg,h.b_nonneg,h.c_nonneg,?_,?_,?_,?_⟩
  · intro i j
    exact (actualOldNativeDirectBareDSmooth432 cut k i j).comp (by fun_prop)
  · simpa only [zero_smul,add_zero,hCap v hv cut k] using h.value
  · have he:actualOldNativeOpLineD1_432 (fun t=>actualOldNativeBareCutCappedPower432 cut (Uexp (v+t•u)) k) 0=
      actualOldNativeOpLineD1_432 (fun t=>(actualOldNativeBareCutSlack432 cut (Uexp (v+t•u)))^k) 0:=by
      ext i j
      unfold actualOldNativeOpLineD1_432
      simpa only [iteratedDeriv_one] using actualOldNativeBareCapLineDerivEq432 R hCap v u hv cut k 1 i j
    rw [he];exact h.first
  · have he:actualOldNativeOpLineD2_432 (fun t=>actualOldNativeBareCutCappedPower432 cut (Uexp (v+t•u)) k) 0=
      actualOldNativeOpLineD2_432 (fun t=>(actualOldNativeBareCutSlack432 cut (Uexp (v+t•u)))^k) 0:=by
      ext i j
      exact actualOldNativeBareCapLineDerivEq432 R hCap v u hv cut k 2 i j
    rw [he];exact h.second
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeBareCappedFullLineJet432
