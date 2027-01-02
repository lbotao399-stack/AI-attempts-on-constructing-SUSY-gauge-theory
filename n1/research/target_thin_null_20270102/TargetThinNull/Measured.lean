import TargetThinNull.Equation

/-! The field equation removes the null slot. Use the original grouped test for the free and local slots. -/

namespace TargetThinNull
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X : RawArray p N Z} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
  {m n : ℕ} {φ ψ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ} {W₀ : Word X.R → ℂ}
variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {π : X.R →ₗ[ℂ] V} {σ : V → X.R} {o : Ops V}
  {T : ℕ → Word V → ℂ} {W' : Word V → ℂ} {P : Word V → Prop} {L : List (Word V)}
variable {B I J : Type} [NormedAddCommGroup B] {u : I → B} {v : J → B}
  {δ κ Q R : ℝ} {F : B → SumOf V} {D : SumOf V}

theorem measured (hc : IsCutoff c) (hS : X.CutoffLimit c β φ S)
    (hW : PeriodLimit ψ S W₀) (grow : Tendsto (fun i => p (ψ i)) atTop atTop)
    (hp : ∀ m, 0 < p m) (hN : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop)
    (a : StrictMono φ)
    (per : PeriodicLaws o (fun m => p (ψ m)) T) (lim : Limits T W')
    (r : ∀ v, π (σ v) = v)
    (hl : ∀ w : Word X.R, Disjoined w → W' (w.map fun e => (π e.1,e.2)) = W₀ w)
    (st : ∀ x, π (X.θ • x) = o.star (π x)) (b : ∀ w ∈ L, future w) (e : P [])
    (f : ∀ i, ∃ y, ‖y‖ ≤ δ ∧ testColumn X c β φ ψ S o T σ W' L P (F (u i + y)) κ)
    (g : ∀ j, ∃ y, ‖y‖ ≤ δ ∧ equation X c β φ ψ π σ o W' L P (F (v j + y)))
    (h : ∃ y, ‖y‖ ≤ Q * R ∧
      testColumn X c β φ ψ S o T σ W' L P (D ++ TargetThinQuotient.scale (-1) (F y)) (κ * R)) :
    measuredCell W' (thetaPlus o) L P u v F D δ κ Q R := by
  refine TargetThinVolume.cell hc hS hW per lim r st hl f (fun j => ?_) h
  obtain ⟨y,y₀,y₁⟩ := g j
  exact ⟨y,y₀,cancel hc hS hW grow hp hN a per lim r hl b e y₁⟩

end
end TargetThinNull

#print axioms TargetThinNull.measured
