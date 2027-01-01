import ExactContacts.LogTail
import LinkVolume.Escaping

/-!
# Any failed late bound has an escaping witness below volume divided by log side
-/

noncomputable section
open scoped ComplexConjugate
open Filter Topology Set Metric
namespace ExactContacts.Volume

open MeasureTheory XuGap.ActualFiniteSU2OverlapU01 LatticeGap
open SeaDisk BoundaryWords ThermalWords TwistedVacuum PairedWords
open LatticeDag.BoundsSplit LatticeDag.Ordered LinkVolume
variable {tr : Trajectory} {i N j k m b : ℕ}

theorem log_escape (h : ¬ Late tr i) :
    ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧
      Vanishing tr i (fun N => middle tr i N * 2^(f N+1)) ∧
      ∀ b, ∃ᶠ N in atTop, ¬ capped tr i N (f N) b := by
  obtain ⟨φ,x,t,g,z⟩ := failing_path (X:=fun _ => ℕ)
    (Q:=fun N k b => b ≤ k → capped tr i N k b) (LinkVolume.middle tr i) h
  have y (b) : b ≤ x (φ b) ∧ ¬ capped tr i (φ b) (x (φ b)) b :=
    Classical.not_imp.mp (g b)
  refine ⟨x,tendsto_atTop.mpr ?_,remove_cap ?_,fun b => ?_⟩
  · intro n
    filter_upwards [(middle_grows tr i).eventually (eventually_ge_atTop n),
      eventually_ge_atTop (φ n)] with N a r
    by_cases u : ∃ k, φ k = N
    · obtain ⟨k,rfl⟩ := u
      exact (t.le_iff_le.mp r).trans (y k).1
    rwa [z N u]
  · intro m
    obtain ⟨b,e⟩ := log_large tr i m
    filter_upwards [log_middle tr i m,cap_mono tr i,e,eventually_ge_atTop (φ b)]
      with N w a q r
    by_cases u : ∃ k, φ k = N
    · obtain ⟨k,rfl⟩ := u
      exact lt_of_not_ge (fun s => (y k).2 (a _ (t.le_iff_le.mp r) (q _ s)))
    rwa [z N u]
  apply not_eventually.mp
  intro q
  obtain ⟨k,d,o,p⟩ := ((eventually_ge_atTop b).and (t.tendsto_atTop.eventually
    ((cap_mono tr i).and q))).exists
  exact (y k).2 (o _ d p)

end ExactContacts.Volume
