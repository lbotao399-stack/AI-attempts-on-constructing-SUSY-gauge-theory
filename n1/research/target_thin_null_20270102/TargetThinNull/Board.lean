import TargetThinNull.Coordinates
import TargetThinNull.Weights

/-! Use concrete coefficient tables and the product tests. A center can use its own list of basis polynomials. -/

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
variable {B I J : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
  {u : I → B} {z : J → B} {δ A Q M w : ℝ} {v : V} {f : Test} {U : Set Space}

def board (X : RawArray p N Z) (c : SU2 → ℝ) (β : ℕ → ℕ → ℝ)
    (φ ψ : ℕ → ℕ) (π : X.R →ₗ[ℂ] V) (σ : V → X.R)
    (S : ℕ → Word X.R → ℂ) (o : Ops V) (T : ℕ → Word V → ℂ) (W' : Word V → ℂ)
    (L : List (Word V)) (P : Word V → Prop) (v : V) (f : Test)
    (u : I → B) (z : J → B) (w A M Q δ : ℝ) : Prop :=
  ∃ (l : ℕ) (χ : Fin l → Space → ℂ) (g : Fin l → Test)
    (b : Fin l → ℕ) (D : ∀ j, Fin (b j) → SumOf V) (a : ∀ j, B →ₗ[ℂ] Fin (b j) → ℂ),
    (l : ℝ) ≤ A * M ^ (4 : ℝ) ∧
    (∀ j x, g j x = χ j x * f x) ∧ (∀ x, f x ≠ 0 → ∑ j, χ j x = 1) ∧
    ∀ j, (∀ i, legal L (D j i)) ∧
      slots X c β φ ψ π σ S o T W' L P u z (fun y => combination (a j y) (D j))
        (piece v (g j)) δ (price M w Q) Q (gain M w A Q)

theorem board_level (hc : IsCutoff c) (hS : X.CutoffLimit c β φ S)
    (hW : PeriodLimit ψ S W₀) (grow : Tendsto (fun i => p (ψ i)) atTop atTop)
    (hp : ∀ m, 0 < p m) (hN : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop)
    (a : StrictMono φ)
    (per : PeriodicLaws o (fun m => p (ψ m)) T) (lim : Limits T W')
    (r : ∀ v, π (σ v) = v)
    (hl : ∀ w : Word X.R, Disjoined w → W' (w.map fun e => (π e.1,e.2)) = W₀ w)
    (st : ∀ x, π (X.θ • x) = o.star (π x))
    (cp : IsCompact (closure U)) (ab : above U) (s : ∀ w ∈ L, safe U w)
    (b : tsupport f ⊆ U) (e : P [])
    (h : board X c β φ ψ π σ S o T W' L P v f u z w A M Q δ) :
    measuredLevel W' (thetaPlus o) L P [(v,f)] u z w A M Q δ := by
  obtain ⟨l,χ,g,l',D,k,cnt,wt,part,checks⟩ := h
  refine ⟨l,fun j y => combination (k j y) (D j),fun j => piece v (g j),
    cnt,weights v P per lim cp ab s b χ wt part,fun j => ?_⟩
  obtain ⟨d,hf,hn,hr⟩ := checks j
  exact ⟨from_coordinates d (k j),measured hc hS hW grow hp hN a per lim r hl st
    (fun t ht => (s t ht).1) e hf hn hr⟩

end
end TargetThinNull

#print axioms TargetThinNull.board
#print axioms TargetThinNull.board_level
