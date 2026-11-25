-- SPDX-License-Identifier: Apache-2.0
import OctoberWilsonCeilingSites
import OctoberUnselectedTraceTransfer

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery
open YangMills YM YM.Spec YM.OPE.Orbits YM.FullVolume YM.Lattice YM.Extraction
open Filter Set Metric YMReview.Acceptance
open scoped Topology

/-- A single bare representative of the centered trace recovers the October
    coefficient from two individual lattice sites in the actual Wilson integral. -/
theorem su2_raw_trace_sites {C : Family su2.core} {p : Extraction.Order} {S : Table C.book}
    (F : Final C p S) (accepted : Accepted su2Simple F) (bounds : FixedBounds C) :
    ∃ v : C.book.Token, S.classTokens v = ⟨4,TraceExtension.center F⟩ ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ᶠ k : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
        dist ((r^8 * (Real.log (r⁻¹))^2) • (wilsonFamily C).finiteMoment N (p.per k)
          (fun _ : Fin 2 => v) (wrap _ ∘ address (C.S.a N) (Hierarchy.timePair r)))
          ((9 / Real.pi^4 : ℝ) : ℂ) < ε := by
  obtain ⟨_,Q,_,_,props,_,core,_⟩ := accepted.source
  obtain ⟨v,hv⟩ := props.reconstruction.represents (⟨4,TraceExtension.center F⟩ : (hierarchy F Q).Tag)
  refine ⟨v,hv,?_⟩
  have token : (hierarchy F Q).project ∘ (fun _ : Fin 2 => v) = fun _ => ⟨4,TraceExtension.center F⟩ := funext fun _ => hv
  apply weighted_ceiling_sites F Q accepted bounds (fun _ => v) Hierarchy.timePair
    (fun _ hr => timePair_separated hr)
  rw [token]
  exact su2_unselected_trace_limit F Q core.services props.nonfree

/-- The input penalty and requested extraction order can be specified before
    choosing the hierarchy and the common microscopic trace representative. -/
theorem funded_su2_raw_trace_sites (b : ℝ) (hb : 0 < b) (o : Extraction.Order) :
    let C := (Independent.fundedRun (GaugeGroup.coreSimple su2Simple) hb).family
    ∃ (q : Extraction.Order) (S : Table C.book) (F : Final C (o.refine q) S) (v : C.book.Token),
      Accepted su2Simple F ∧ S.classTokens v = ⟨4,TraceExtension.center F⟩ ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ᶠ k : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
        dist ((r^8 * (Real.log (r⁻¹))^2) • (wilsonFamily C).finiteMoment N ((o.refine q).per k)
          (fun _ : Fin 2 => v) (wrap _ ∘ address (C.S.a N) (Hierarchy.timePair r)))
          ((9 / Real.pi^4 : ℝ) : ℂ) < ε := by
  let R := Independent.fundedRun (GaugeGroup.coreSimple su2Simple) hb
  obtain ⟨_,_,orders⟩ := from_construction_run su2 su2Simple b hb
  obtain ⟨q,_,S,F,_,_,_,_,accepted,_⟩ := orders o
  obtain ⟨v,eqn,result⟩ := su2_raw_trace_sites F accepted (genuine R (GaugeGroup.coreSimple su2Simple))
  exact ⟨q,S,F,v,accepted,eqn,result⟩

end OctoberRecovery
#print axioms OctoberRecovery.su2_raw_trace_sites
#print axioms OctoberRecovery.funded_su2_raw_trace_sites
