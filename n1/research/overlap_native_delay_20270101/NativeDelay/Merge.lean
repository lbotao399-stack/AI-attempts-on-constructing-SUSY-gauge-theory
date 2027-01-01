import NativeDelay.Cells

/-! Combine the cutoff for the simultaneous filtration with the cutoff for all prices. Each resulting row keeps a full final interval. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
open LatticeGap (Raw Label)
open LatticeCharacter LevelFlow
open LatticeGap (Trajectory Renormalization)
open LatticeDag.OneMap OrderedIndex
open NativeFlow
open NativeBound
namespace NativeDelay

open LatticeGap (Factor wordWeight polyDim)
open LatticeDag.Symmetry (coeffL)
open WeightTurn
variable {tr : Trajectory} {s : ℕ → ℕ → Prop} {J : Columns} {d i N : ℕ} {v : Label}
variable {E : Region} {b : ℕ → Delay} {D : Renormalization tr}

def Delay.both (c e : Delay) : Delay :=
  ⟨max c.first e.first,fun i => max (c.cutoff i) (e.cutoff i)⟩

theorem Delay.both_keep (c e : Delay) :
    (c.both e).keep s i N ↔ c.keep s i N ∧ e.keep s i N := by
  simp only [Delay.keep,Delay.both,max_le_iff]
  tauto

theorem late_onset {P : ℕ → ℕ → Prop}
    (a : ∀ᶠ i in atTop, ∀ᶠ N in atTop, P i N) :
    ∃ c : Delay, ∀ i N, c.first ≤ i → c.cutoff i ≤ N → P i N := by
  obtain ⟨r,t⟩ := eventually_atTop.mp a
  have h (i : ℕ) : ∃ k, ∀ N, r ≤ i → k ≤ N → P i N := by
    by_cases e : r ≤ i
    · obtain ⟨k,v⟩ := eventually_atTop.mp (t i e)
      exact ⟨k,fun N _ => v N⟩
    exact ⟨0,fun _ b => (e b).elim⟩
  choose k v using h
  exact ⟨⟨r,k⟩,v⟩

theorem Uniform.reduce {t : ℕ → ℕ → Prop} {ι : Type} {w : ι → ℝ}
    {f : ι → ℕ → ℕ → ℝ} (h : Uniform tr s w f)
    (g : ∀ i N, t i N → s i N) : Uniform tr t w f := by
  intro z ε e
  obtain ⟨C,b,v⟩ := h z ε e
  exact ⟨C,b,fun i N u => v i N (g i N u)⟩

theorem for_weight (a : ∀ᶠ i in atTop, FixedPeriod tr E J d i) :
    ∃ c : Delay, (∀ i N, c.keep (E d) i N → filtered J d i N) ∧
      Uniform tr (c.keep (E d)) (cost d) (reading J d) := by
  letI := queries d
  obtain ⟨g,p⟩ := late_onset (a.mono fun _ x => x.1)
  obtain ⟨l,b⟩ := delay_iff.mpr (a.mono fun _ x => x.2)
  refine ⟨g.both l,fun i N u => ?_,b.reduce fun i N u => ((g.both_keep l).mp u).2⟩
  obtain ⟨e,y,z⟩ := ((g.both_keep l).mp u).1
  exact p i N y z e

theorem LocalPrices.priced (a : LocalPrices tr E J) :
    ∃ b, Priced tr (restrict E b) J := by
  choose b h using fun d => for_weight (a d)
  exact ⟨b,priced_iff.mpr h⟩

end NativeDelay

#print axioms NativeDelay.Delay.both_keep
#print axioms NativeDelay.late_onset
#print axioms NativeDelay.Uniform.reduce
#print axioms NativeDelay.for_weight
#print axioms NativeDelay.LocalPrices.priced
