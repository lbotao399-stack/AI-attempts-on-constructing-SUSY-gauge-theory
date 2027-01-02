import TargetThinNull.Equivalent

/-! Project the raw rows after taking their readings. The off-diagonal equality is the only fact needed about the quotient. -/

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

def imageRow {A B : Type} (f : A → B) (D : SumOf A) : SumOf B :=
  D.map fun t => (t.1,t.2.map fun e => (f e.1,e.2))

theorem read_image (hl : ∀ w : Word X.R, Disjoined w →
      W' (w.map fun e => (π e.1,e.2)) = W₀ w)
    {D : SumOf X.R} (h : ∀ t ∈ D, Disjoined t.2) :
    applySum W' (imageRow π D) = applySum W₀ D := by
  induction D with
  | nil => rfl
  | cons t D ih =>
    change t.1 * W' _ + applySum W' (imageRow π D) = t.1 * W₀ t.2 + applySum W₀ D
    rw [hl _ (h _ (List.mem_cons_self ..)),ih fun _ hx => h _ (List.mem_cons_of_mem _ hx)]

theorem image_extend (r : ∀ v, π (σ v) = v) (D : SumOf X.R) (q : Word V) :
    imageRow π (extend D (q.map fun e => (σ e.1,e.2))) = extend (imageRow π D) q := by
  simp [imageRow,extend,Function.comp_def,r]

end
end TargetThinNull

#print axioms TargetThinNull.imageRow
#print axioms TargetThinNull.read_image
#print axioms TargetThinNull.image_extend
