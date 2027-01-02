import TargetThinVolume.Subwords

/-! A single cutoff family supplies both for the free columns and for the specified label the norm errors needed before taking the null quotient. -/

namespace TargetThinVolume
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X : RawArray p N Z} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
  {m n : ℕ} {φ ψ : ℕ → ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V] {π : X.R →ₗ[ℂ] V} {σ : V → X.R}
  {o : Ops V} {S : ℕ → Word X.R → ℂ} {W : Word X.R → ℂ}
  {T : ℕ → Word V → ℂ} {W' : Word V → ℂ} {D : SumOf V}
open TargetThinQuotient
variable {κ : ℝ} {P : Word V → Prop} {L : List (Word V)}
def testColumn (X : RawArray p N Z) (c : SU2 → ℝ) (β : ℕ → ℕ → ℝ) (φ ψ : ℕ → ℕ)
    (S : ℕ → Word X.R → ℂ) (o : Ops V) (T : ℕ → Word V → ℂ) (σ : V → X.R)
    (W' : Word V → ℂ) (L : List (Word V)) (P : Word V → Prop) (D : SumOf V) (κ : ℝ) : Prop :=
  ∃ Y R, uses P Y ∧ equal W' (thetaPlus o) L D (Y ++ R) ∧
    ∀ w ∈ L, listTest X c β φ ψ S o T σ W' (extend R w) κ

theorem cell (hc : IsCutoff c) (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    (per : PeriodicLaws o (fun m => p (ψ m)) T) (lim : Limits T W')
    (r : ∀ v, π (σ v) = v) (st : ∀ x, π (X.θ • x) = o.star (π x))
    (hl : ∀ w : Word X.R, Disjoined w → W' (w.map fun e => (π e.1,e.2)) = W w)
    {B I J : Type} [NormedAddCommGroup B] {u : I → B} {n : J → B} {T₀ : B → SumOf V}
    {δ Q R : ℝ}
    (f : ∀ i, ∃ e, ‖e‖ ≤ δ ∧ testColumn X c β φ ψ S o T σ W' L P (T₀ (u i + e)) κ)
    (g : ∀ i, ∃ e, ‖e‖ ≤ δ ∧ discarded W' (thetaPlus o) L P (T₀ (n i + e)))
    (h : ∃ y, ‖y‖ ≤ Q * R ∧
      testColumn X c β φ ψ S o T σ W' L P (D ++ scale (-1) (T₀ y)) (κ * R)) :
    measuredCell W' (thetaPlus o) L P u n T₀ D δ κ Q R := by
  refine ⟨fun i => ?_,g,?_⟩
  · obtain ⟨e,a,Y,F,l,t,q⟩ := f i
    exact ⟨e,a,simultaneous hc hS hW per lim r st hl l t q⟩
  · obtain ⟨y,a,Y,F,l,t,q⟩ := h
    exact ⟨y,a,simultaneous hc hS hW per lim r st hl l t q⟩

end
end TargetThinVolume

#print axioms TargetThinVolume.testColumn
#print axioms TargetThinVolume.cell
