import Step05ActualNativeLiftedBasisNoAlias432
import Mathlib.Analysis.Normed.Group.Tannery

/-! Literal one-cover Fourier matrix periodization converges at any
fixed lifted displacement, using actual no-alias and the same
absolutely summable Fourier coefficient. This is the entrywise
periodization used by original A0 and G0/T0 source rebinds. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open scoped Topology BigOperators
open Filter

def rawTopNativeLiftedCoverPeriodSum432(K:LiftVector→ℝ)(z:LiftVector)(n:ℕ):ℝ:=
  letI : NeZero (n+1):=⟨Nat.succ_ne_zero _⟩
  ∑'w,if rawTopNativePeriodizeLiftSite432 (n:=n+1) w=rawTopNativePeriodizeLiftSite432 (n:=n+1) z then K w else 0

theorem rawTopNativeLiftedCoverPointLimit432(K:LiftVector→ℝ)(hK:Summable (fun z=>|K z|))(z:LiftVector):
    Tendsto (rawTopNativeLiftedCoverPeriodSum432 K z) atTop (𝓝 (K z)):=by
  classical
  let F:=fun (n:ℕ)(w:LiftVector)=>letI : NeZero (n+1):=⟨Nat.succ_ne_zero _⟩
    if rawTopNativePeriodizeLiftSite432 (n:=n+1) w=rawTopNativePeriodizeLiftSite432 (n:=n+1) z then K w else 0
  let G:=fun w:LiftVector=>if w=z then K w else 0
  have hG:(∑'w:LiftVector,G w)=K z:=by unfold G;simp
  rw [←hG]
  change Tendsto (fun n=>∑'w,F n w) atTop (𝓝 (∑'w,G w))
  apply tendsto_tsum_of_dominated_convergence (G:=ℝ) (f:=F) (g:=G) hK
  · intro w
    let P:=∑a:Fin 4,((z a).natAbs+(w a).natAbs)
    have hz(a:Fin 4):|z a|≤(P:ℤ):=by
      rw [←Int.natCast_natAbs]
      exact_mod_cast (show (z a).natAbs≤P from (Nat.le_add_right _ _).trans
        (Finset.single_le_sum (f:=fun b:Fin 4=>((z b).natAbs+(w b).natAbs)) (fun _ _=>Nat.zero_le _) (Finset.mem_univ a)))
    have hw(a:Fin 4):|w a|≤(P:ℤ):=by
      rw [←Int.natCast_natAbs]
      exact_mod_cast (show (w a).natAbs≤P from (Nat.le_add_left _ _).trans
        (Finset.single_le_sum (f:=fun b:Fin 4=>((z b).natAbs+(w b).natAbs)) (fun _ _=>Nat.zero_le _) (Finset.mem_univ a)))
    have hev:∀ᶠ n in atTop,F n w=G w:=by
      filter_upwards [eventually_ge_atTop (2*P)] with n hn
      letI : NeZero (n+1):=⟨Nat.succ_ne_zero _⟩
      have h:rawTopNativePeriodizeLiftSite432 (n:=n+1) w=rawTopNativePeriodizeLiftSite432 (n:=n+1) z↔w=z:=by
        exact ⟨rawTopNativeLiftSiteNoAlias432 P (by omega) w z hw hz,fun h=>congrArg _ h⟩
      unfold F G
      by_cases hEq:w=z
      · simp [hEq]
      · have hne:rawTopNativePeriodizeLiftSite432 (n:=n+1) w≠rawTopNativePeriodizeLiftSite432 (n:=n+1) z:=fun he=>hEq (h.mp he)
        simp [hEq,hne]
    exact Tendsto.congr' (hev.mono (fun _ hn=>hn.symm)) tendsto_const_nhds
  · exact Eventually.of_forall (fun n w=>by unfold F;split <;> simp [Real.norm_eq_abs])
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeLiftedCoverPointLimit432
