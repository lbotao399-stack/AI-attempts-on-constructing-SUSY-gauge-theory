import TargetThinVolume.Correction

/-! Read each corrected subword on the same array. A common finite sum may be tested against all forward bras. The coefficient budget is taken after fixing the correction identity. -/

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
def listTest (X : RawArray p N Z) (c : SU2 → ℝ) (β : ℕ → ℕ → ℝ)
    (φ ψ : ℕ → ℕ) (S : ℕ → Word X.R → ℂ) (o : Ops V) (T : ℕ → Word V → ℂ)
    (σ : V → X.R) (W' : Word V → ℂ) (D : SumOf V) (κ : ℝ) : Prop :=
  ∃ (l : ℕ) (a : Fin l → ℂ) (z : Fin l → SumOf V) (b : Fin l → ℝ),
    equal W' (thetaPlus o) [[]] D (combination a z) ∧
    (∀ j, 0 ≤ b j ∧ ∃ᶠ i in atTop, placed X c β φ ψ S o T σ (z j) i (b j)) ∧
    (∑ j, ‖a j‖ * b j) ≤ κ

theorem corrected_reading (hc : IsCutoff c) (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    (per : PeriodicLaws o (fun m => p (ψ m)) T) (lim : Limits T W')
    (r : ∀ v, π (σ v) = v) (st : ∀ x, π (X.θ • x) = o.star (π x))
    (hl : ∀ w : Word X.R, Disjoined w → W' (w.map fun e => (π e.1,e.2)) = W w)
    (h : listTest X c β φ ψ S o T σ W' D κ) :
    osNorm W' (thetaPlus o) D ≤ κ := by
  obtain ⟨l,a,z,b,e,u,y⟩ := h
  refine (corrected (oriented per lim) e ?_).trans y
  exact fun j => reading hc hS hW per lim r st hl (permitted (members e.2.1 j))
    (u j).1 (u j).2

theorem simultaneous (hc : IsCutoff c) (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    (per : PeriodicLaws o (fun m => p (ψ m)) T) (lim : Limits T W')
    (r : ∀ v, π (σ v) = v) (st : ∀ x, π (X.θ • x) = o.star (π x))
    (hl : ∀ w : Word X.R, Disjoined w → W' (w.map fun e => (π e.1,e.2)) = W w)
    {Y R : SumOf V} (l : uses P Y)
    (e : equal W' (thetaPlus o) L D (Y ++ R))
    (q : ∀ w ∈ L, listTest X c β φ ψ S o T σ W' (extend R w) κ) :
    residual W' (thetaPlus o) L P D κ :=
  ⟨Y,R,l,e,fun w hw => corrected_reading hc hS hW per lim r st hl (q w hw)⟩

end
end TargetThinVolume

#print axioms TargetThinVolume.listTest
#print axioms TargetThinVolume.corrected_reading
#print axioms TargetThinVolume.simultaneous
