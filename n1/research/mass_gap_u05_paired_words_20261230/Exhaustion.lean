import PairedWords.Gas

/-! Allow convergent exhaustions by finite, possibly growing packing systems with the same bound. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory
variable {X I J : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
variable {M ε : ℝ} {d : ℕ}

variable [CompleteSpace X]

def Exhausted (M ε : ℝ) (x y : X) : Prop :=
  ∃ p q : ℕ → X, Tendsto p atTop (𝓝 x) ∧ Tendsto q atTop (𝓝 y) ∧
    ∀ᶠ j in atTop, Packed M ε (p j) (q j)

theorem Packed.exhaust {x y : X} (h : Packed M ε x y) :
    Exhausted M ε x y :=
  ⟨fun _ => x,fun _ => y,tendsto_const_nhds,tendsto_const_nhds,Eventually.of_forall fun _ => h⟩

theorem Exhausted.estimate {x y : X} (h : Exhausted M ε x y) (he : 0 ≤ ε) :
    Within M (M * ε) x y := by
  obtain ⟨p,q,hp,hq,hpq⟩ := h
  exact ⟨le_of_tendsto hp.norm (hpq.mono fun _ hk => (hk.ket he).left),
    le_of_tendsto hq.norm (hpq.mono fun _ hk => (hk.ket he).right),
    le_of_tendsto (hp.sub hq).norm (hpq.mono fun _ hk => (hk.ket he).bound)⟩

#print axioms PairedWords.Exhausted
#print axioms PairedWords.Packed.exhaust
#print axioms PairedWords.Exhausted.estimate

end PairedWords
end
