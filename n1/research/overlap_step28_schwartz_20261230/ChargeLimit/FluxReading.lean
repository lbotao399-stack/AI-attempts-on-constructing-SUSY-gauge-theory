import ChargeLimit.FluxPositive

/-! Local variations may depend on the surface, the word and the
positive time. Only paired residuals have to vanish. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology InnerProductSpace SchwartzMap
namespace ChargeLimit.Heat
variable {D E : Type} [AddCommGroup D] [Module ℂ D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {G : Entries D} {S : ℝ → Three → D → D} {s t : ℝ}
open Complex
open Spectral Physical
namespace Flux


structure Local (D : Type) where
  left : Fin 2 → D
  right : Fin 2 → D
  lr : Fin 2 → Fin 2 → D
  rl : Fin 2 → Fin 2 → D

/-- Fixed inspection of one finite word sum at one positive time.
The jl and jr readings move the outer variation across the reflection. -/
structure Reading (G : Entries D) (S : ℝ → Three → D → D) (t : ℝ) (x : D)
    (p : Fin 4 → ℝ) (c : ℝ) (L : ℕ → Local D) : Prop where
  scale : 0 < c
  jl : ∀ i j, Tendsto (fun n => G x (S t 0 ((L n).lr i j)) -
      G ((L n).right i) (S t 0 ((L n).right j))) atTop (𝓝 0)
  jr : ∀ i j, Tendsto (fun n => G x (S t 0 ((L n).rl i j)) -
      G ((L n).left j) (S t 0 ((L n).left i))) atTop (𝓝 0)
  mixed : ∀ i j, Tendsto (fun n => G x (S t 0 ((L n).lr i j)) +
      G x (S t 0 ((L n).rl i j))) atTop (𝓝 ((c:ℂ) * target p i j))

theorem Reading.squares {x : D} {p : Fin 4 → ℝ} {c : ℝ} {L : ℕ → Local D}
    (h : Reading G S t x p c L) : Squares G S t p := by
  refine ⟨c,h.scale,fun n => (L n).left,fun n => (L n).right,fun i j => ?_⟩
  have he := (h.mixed i j).sub ((h.jl i j).add (h.jr i j))
  rw [zero_add,sub_zero] at he
  exact he.congr' (Eventually.of_forall fun n => by abel)

def Test (G : Entries D) (S : ℝ → Three → D → D) : Prop :=
  ∀ t, 0 < t → ∀ x, ∃ p, Axes G S t x p ∧ ∃ c L, Reading G S t x p c L

theorem Test.pauli (h : Test G S) (hg : Gram G) (w : ShiftLaw G S) :
    PauliTest G S := by
  intro t ht x
  obtain ⟨p,hp,c,L,he⟩ := h t ht x
  exact ⟨p,hp,he.squares.half hg w ht⟩

theorem Test.words (h : Test G S) (hg : Gram G) (w : ShiftLaw G S) :
    EuclideanWords G S := ⟨hg,w,(h.pauli hg w).step w hg⟩

end Flux
end ChargeLimit.Heat
