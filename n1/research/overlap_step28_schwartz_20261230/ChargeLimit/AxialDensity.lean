import ChargeLimit.OddGenerator

/-! A density criterion forcing rank at most two. The extraction
of the generators uses neither energy positivity nor an input bound
on the number of translation-invariant vectors. -/
noncomputable section
open Paper
namespace ChargeLimit.GNS
open Physical Ordered Vacua
variable {m : Word → ℂ}

theorem AxialSpan.pair (hd : AxialSpan m) (hf : FieldNumbers m)
    (hi : Invariant (entry m)) (hz : AxialZeros m) :
    ∃ u : Word, (u = [] ∨ OddProduct u) ∧ Generates m ![[],u] := by
  let Z : Data := ⟨fun _ _ => 0⟩
  let R := hilbert hf.positive
  let W := R.prior hi Z hf
  have he : vacuumNumber (kinBase W) = m := funext fun w => R.moment hi Z _ w
  have hu : ‖(R.theory hi Z).vacuum‖ = 1 := R.vacuum_unit hf.unit
  rw [← he] at hd hz ⊢
  exact axial_pair W hu hd hz

theorem AxialSpan.rank_two (hd : AxialSpan m) (hf : FieldNumbers m)
    (hi : Invariant (entry m)) (hz : AxialZeros m) : RankAtMost m 2 := by
  obtain ⟨_,_,h⟩ := hd.pair hf hi hz
  exact h.rank

theorem axial_span_iff (hf : FieldNumbers m) (hi : Invariant (entry m)) (hz : AxialZeros m) :
    AxialSpan m ↔ AxialFrame m := by
  refine ⟨fun hd => ?_,AxialFrame.dense⟩
  obtain ⟨u,hu,h⟩ := hd.pair hf hi hz
  refine ⟨2,_,h,?_⟩
  intro t
  fin_cases t
  · exact .inl rfl
  exact hu

end ChargeLimit.GNS
