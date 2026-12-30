import ToVIClaim
import ToVIPoint
import ToVISmear

/-! A weak packet needs no choice of a strongly measurable vector field. -/
noncomputable section
open Set Filter Topology MeasureTheory
open GoT GoT.Theory EuclideanTotal
namespace OSInsertion

theorem packet : PacketClaim := by
  intro W T A K gram d B P m b test D j
  obtain ⟨n,V,g,u,s,a⟩ := test
  have pick (x : Fin (n+1) → E4) :
      ∃ y, PointData T P A K V x (u x) →
        Tendsto (fun k => A (u x k)) atTop (𝓝 y) ∧ Positive x ∧ AtPoints B D V x y := by
    by_cases h : PointData T P A K V x (u x)
    · obtain ⟨y,r⟩ := point gram d m j h
      exact ⟨y,fun _ => r⟩
    exact ⟨0,fun e => (h e).elim⟩
  choose F f using pick
  refine ⟨n,V,g,F,?_,smear gram d s ?_⟩
  · exact a.mono fun x hx h => (f x (hx h)).2
  exact a.mono fun x hx h => (f x (hx h)).1

#print axioms OSInsertion.packet
end OSInsertion
