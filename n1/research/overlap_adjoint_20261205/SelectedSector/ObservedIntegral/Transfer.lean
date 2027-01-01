import MovingIntegral.Actual

/-! Transfer the actual successive derivative, including all intermediate existence statements, across a germ on a single ordered word. -/
namespace XuGap.ObservedIntegral
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open OrderedLinks (ordered slots flow turn successive regular slices)
open Filter Topology

variable {m n : ℕ} {V : Config m} {h : Fin n → Link m → Fin 3 → ℝ}
    {f g : Config m → ℂ}

theorem transfer (e : ∀ᶠ y : Fin n → ℝ in 𝓝 0, f (flow 1 h y V) = g (flow 1 h y V))
    (p : regular 1 g h V) :
    regular 1 f h V ∧ successive 1 f h V = successive 1 g h V := by
  induction n generalizing V with
  | zero => exact ⟨trivial,e.self_of_nhds⟩
  | succ n ih =>
    rw [regular] at p
    have a : ∀ᶠ s in 𝓝 (0:ℝ), regular 1 f (Fin.tail h) (turn 1 (h 0) s V) ∧
        successive 1 f (Fin.tail h) (turn 1 (h 0) s V) =
          successive 1 g (Fin.tail h) (turn 1 (h 0) s V) := by
      filter_upwards [slices e,p.2] with s hs v
      refine ih ?_ v
      filter_upwards [hs] with y hy
      rwa [OrderedLinks.split] at hy
    have eq : (fun s => successive 1 f (Fin.tail h) (turn 1 (h 0) s V)) =ᶠ[𝓝 0]
        (fun s => successive 1 g (Fin.tail h) (turn 1 (h 0) s V)) := a.mono fun _ r => r.2
    rw [regular,successive,successive]
    exact ⟨⟨p.1.congr_of_eventuallyEq eq,a.mono fun _ q => q.1⟩,eq.deriv_eq⟩

theorem along (e : ∀ᶠ y : Fin n → ℝ in 𝓝 0,
    f (ordered (slots h) V 1 y) = g (ordered (slots h) V 1 y))
    (p : regular 1 g h V) :
    regular 1 f h V ∧ successive 1 f h V = successive 1 g h V := by
  apply transfer _ p
  simpa only [OrderedLinks.flow_eq] using e

end
end XuGap.ObservedIntegral
#print axioms XuGap.ObservedIntegral.transfer
#print axioms XuGap.ObservedIntegral.along
