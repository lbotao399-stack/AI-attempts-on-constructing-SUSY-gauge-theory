import Step05ActualOriginalBareWilsonChronology432
import Mathlib.Analysis.Normed.Group.Tannery

/-! On the actual numbered original anchored Laurent cover, an
absolutely summable coefficient bank is recovered from the true
mesh congruence aliases as its physical period tends to infinity.
This pays the native limit receiver itself. Actual full bank
absolute summability and exact finite physical periodization are
separate source obligations, not inferred from limUnder. -/
noncomputable section
set_option autoImplicit false
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeCanonicalLiftPath851
open Filter
open scoped Topology BigOperators
open Classical

def rawTopSameMeshAlias432 {k:ℕ}(p:ℕ)(x z:Fin k→LiftVector):Prop:=
  ∀j μ,(x j μ:ZMod p)=(z j μ:ZMod p)

def rawTopActualAliasSum432 {k:ℕ}(K:(Fin k→LiftVector)→ℝ)(p:ℕ)(z:Fin k→LiftVector):ℝ:=
  ∑'x,if rawTopSameMeshAlias432 p x z then K x else 0

theorem rawTopAliasEventuallyCorrect432 {k:ℕ}(ps:ℕ→ℕ)(hp:Tendsto ps atTop atTop)
    (x z:Fin k→LiftVector):
    ∀ᶠ n in atTop,rawTopSameMeshAlias432 (ps n) x z ↔ x=z:=by
  by_cases hx:x=z
  · subst x
    exact Filter.Eventually.of_forall (fun n=>by simp [rawTopSameMeshAlias432])
  · have hne:∃j μ,x j μ≠z j μ:=by
      by_contra! h
      exact hx (funext fun j=>funext fun μ=>h j μ)
    obtain ⟨j,μ,hj⟩:=hne
    have hdiff:z j μ-x j μ≠0:=sub_ne_zero.mpr hj.symm
    have hev:∀ᶠ n in atTop,(z j μ-x j μ).natAbs+1≤ps n:=
      (tendsto_atTop.1 hp) _
    filter_upwards [hev] with n hn
    constructor
    · intro h
      have hd:= (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (h j μ)
      have ha:=Int.natAbs_le_of_dvd_ne_zero hd hdiff
      simp only [Int.natAbs_natCast] at ha
      omega
    · intro h
      exact False.elim (hx h)

theorem rawTopActualAliasTendsto432 {k:ℕ}(ps:ℕ→ℕ)(hp:Tendsto ps atTop atTop)
    (K:(Fin k→LiftVector)→ℝ)(hK:Summable (fun x=>‖K x‖))(z:Fin k→LiftVector):
    Tendsto (fun n=>rawTopActualAliasSum432 K (ps n) z) atTop (𝓝 (K z)):=by
  have hpoint (x:Fin k→LiftVector):
      Tendsto (fun n=>if rawTopSameMeshAlias432 (ps n) x z then K x else 0)
        atTop (𝓝 (if x=z then K x else 0)):=by
    have heq : (fun _n:ℕ=>if x=z then K x else 0) =ᶠ[atTop]
        (fun n=>if rawTopSameMeshAlias432 (ps n) x z then K x else 0) := by
      filter_upwards [rawTopAliasEventuallyCorrect432 ps hp x z] with n hn
      simp only [hn]
    exact Tendsto.congr' heq tendsto_const_nhds
  have h:=tendsto_tsum_of_dominated_convergence (G:=ℝ)
    (f:=fun n x=>if rawTopSameMeshAlias432 (ps n) x z then K x else 0)
    (g:=fun x=>if x=z then K x else 0) hK hpoint
    (Filter.Eventually.of_forall (fun n x=>by split <;> simp))
  simpa [rawTopActualAliasSum432,tsum_ite_eq] using h

/-- A mesh emitter is registered only by the actual same-period
alias equality, and under that concrete source proof recovers
exactly the original absolute cover, not a shortest lattice lift. -/
theorem rawTopRegisteredActualMeshRecovery432 {k:ℕ}(ps:ℕ→ℕ)(hp:Tendsto ps atTop atTop)
    (K:(Fin k→LiftVector)→ℝ)(hK:Summable (fun x=>‖K x‖))
    (actual:ℕ→(Fin k→LiftVector)→ℝ)(z:Fin k→LiftVector)
    (hsame:∀ᶠ n in atTop,actual n z=rawTopActualAliasSum432 K (ps n) z):
    limUnder atTop (fun n=>actual n z)=K z:=by
  apply Tendsto.limUnder_eq
  exact Tendsto.congr' (hsame.mono (fun n hn=>hn.symm)) (rawTopActualAliasTendsto432 ps hp K hK z)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopAliasEventuallyCorrect432
#print axioms Step17Source.Occupied.Marked.rawTopActualAliasTendsto432
#print axioms Step17Source.Occupied.Marked.rawTopRegisteredActualMeshRecovery432
