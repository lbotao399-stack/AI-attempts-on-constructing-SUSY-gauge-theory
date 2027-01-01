import ActualHistoryExteriorTopDegree432
import ActualHistoryExteriorLiftAnalyticClosure432

/-! Genuine actual top-degree closure vanishes throughout the same
open complex domain, including harmonic by continuity along one
physical complex coordinate. No arbitrary quotient at zero. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Set Filter
open scoped Topology

theorem actualHistoryExteriorTopAnalyticZero432 (ε:ℤ)(hε:ε=1 ∨ ε= -1)
    (D:Set HistMomentum)(hDom:ActualHistLiftLocalDomain432 D)
    (u:HistExteriorSymbol)(hu:ActualHistDegreeSupported432 4 u)
    (ha:ActualHistExteriorAnalytic432 D u)
    (hc:∀p∈D,∀J,histExteriorContract ε 4 u p J=0):
    ∀p∈D,∀J,u p J=0:=by
  have hnon (p:HistMomentum)(hp:p∈D)(hn:p≠0):u p Finset.univ=0:=by
    obtain ⟨a,hq⟩:=actualHistExteriorPuncturedQ432 ε hε p (hDom.strip p hp) hn
    exact actualHistExteriorTopClosedZero432 ε u p (hc p hp) a hq
  intro p hp J
  by_cases hJ:J=Finset.univ
  · subst J
    by_cases hz:p=0
    · subst p
      let f:ℂ→HistMomentum:=fun z=>Function.update 0 (0:Fin 4) z
      have hf0:f 0=0:=by simp [f,Function.update_eq_self]
      have hcont:Continuous f:=by
        apply continuous_pi
        intro i
        by_cases h:i=0
        · subst i
          have he:(fun z:ℂ=>f z (0:Fin 4))=id:=by funext z; simp [f]
          rw [he]
          exact continuous_id
        · simpa [f,h] using (continuous_const:Continuous fun _:ℂ=>(0:ℂ))
      have hfc:ContinuousAt (fun z:ℂ=>u (f z) Finset.univ) 0:=by
        have hU:ContinuousAt (fun q=>u q Finset.univ) (f 0):=by
          rw [hf0]
          exact (ha Finset.univ _ hp).continuousAt
        exact hU.comp' hcont.continuousAt
      have hmem:∀ᶠ z in 𝓝 (0:ℂ),f z∈D:=by
        have h:D∈𝓝 (f 0):=by rw [hf0]; exact hDom.isOpen.mem_nhds hp
        exact hcont.continuousAt.eventually h
      have hev:(fun z:ℂ=>u (f z) Finset.univ)=ᶠ[𝓝[≠] (0:ℂ)] (fun _=>0):=by
        filter_upwards [eventually_nhdsWithin_of_eventually_nhds hmem,eventually_mem_nhdsWithin] with z hdz hz
        have hne:z≠0:=by simpa using hz
        apply hnon _ hdz
        intro he
        apply hne
        have h:=congrFun he (0:Fin 4)
        simpa [f] using h
      have ht: Tendsto (fun z:ℂ=>u (f z) Finset.univ) (𝓝[≠] (0:ℂ))
          (𝓝 (u 0 Finset.univ)):=by
        simpa [hf0] using hfc.tendsto.mono_left nhdsWithin_le_nhds
      letI:NeBot (𝓝[≠] (0:ℂ)):=inferInstance
      exact tendsto_nhds_unique_of_eventuallyEq ht tendsto_const_nhds hev
    · exact hnon p hp hz
  · apply hu p J
    intro hcard
    exact hJ (Finset.eq_univ_of_card J (by simpa using hcard))

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistoryExteriorTopAnalyticZero432
