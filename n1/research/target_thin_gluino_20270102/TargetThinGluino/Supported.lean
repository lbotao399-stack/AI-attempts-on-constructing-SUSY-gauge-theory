import TargetThinGluino.Wrapped
import TargetThinGluino.TameInsertion
import TargetReconstruction.TargetCutoffs.Wrapped

/-! Arbitrary measurable masks on the links enter before multiplication by the spectator. For the identity alone, even measurability is unnecessary. -/

namespace TargetThinGluino
noncomputable section
open Paper Matrix MeasureTheory TargetReconstruction TargetGenerationWords TargetThinVolume
open scoped Matrix.Norms.L2Operator ComplexOrder SchwartzMap
variable {p : ℕ → ℝ} {K : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
  {X : RawArray p K Z} {m n : ℕ} {c : SU2 → ℝ} {β : ℝ}

def weighted {N : ℕ+} (a : Links N → ℂ) (i : Component N) (v : Stencil N)
    (U : Links N) : Grassmann N := a U • insert (fun _ => i) (atField v) U

theorem tame_weighted {N : ℕ+} {a : Links N → ℂ} (i : Component N) (v : Stencil N)
    (ha : Measurable a) (hb : ∃ M, ∀ U, ‖a U‖ ≤ M) (hv : ∀ r ∈ v, Tame r) :
    Tame (weighted a i v) :=
  Tame.smul ha hb (tame_insert i v hv)

theorem weighted_vanish {N : ℕ+} (hc : IsCutoff c) (a : Links N → ℂ) (i : Component N)
    (v : Stencil N) (W : Links N → Grassmann N) (h : ∀ U, a U ≠ 0 → absent i (W U)) :
    latticeIntegral β c (weighted a i v * W) = 0 := by
  have g : weighted a i v * W =
      insert (fun _ => i) (atField v) * (fun U => a U • W U) := by
    funext U
    rw [Pi.mul_apply, Pi.mul_apply, weighted, smul_mul_assoc, mul_smul_comm]
  rw [g]
  exact separated hc _ _ _ fun U => absent_of_weight (h U)

theorem weighted_vacuum {N : ℕ+} (hc : IsCutoff c) (a : Links N → ℂ) (i : Component N)
    (v : Stencil N) : latticeIntegral β c (weighted a i v) = 0 := by
  simpa only [mul_one] using weighted_vanish (β := β) hc a i v 1 (fun _ _ => absent_one i)

theorem boxed {N : ℕ+} (d : ℝ) (hd : 0 < d) (x : Lattice N) (f : Test)
    (hf : ∀ y ∈ tsupport f, ∀ μ, |y μ| < d/2) (b : Bool)
    (h : wrapped d b f (position (d / N) x) ≠ 0) :
    position (d / N) x ∈ tsupport f := by
  obtain ⟨s,t⟩ := wrappedBox N d x f hd hf
  cases b
  · exact (h t).elim
  · rw [s] at h
    exact subset_tsupport f h

theorem physical_vanish (hc : IsCutoff c) (X : RawArray p K Z) (m n : ℕ)
    (a : Links (K m n) → ℂ) (i : Component (K m n)) (v : Stencil (K m n))
    (w : Word X.R) (ht : ∀ e ∈ w, e.1 ∈ LinearMap.range X.b)
    (hd : 0 < p m) (hf : ∀ e ∈ w, ∀ y ∈ tsupport e.2, ∀ μ, |y μ| < p m / 2)
    (hs : ∀ e ∈ w, position (p m / K m n) i.1 ∉ tsupport e.2) :
    latticeIntegral β c (weighted a i v * insertion X m n w) = 0 := by
  apply weighted_vanish hc
  intro U _
  apply absent_wrapped
  apply target_wrapped _ _ _ _ _ ht
  intro e he b
  by_contra h
  exact hs e he (boxed _ hd _ _ (hf e he) b h)

end
end TargetThinGluino

#print axioms TargetThinGluino.weighted
#print axioms TargetThinGluino.tame_weighted
#print axioms TargetThinGluino.weighted_vanish
#print axioms TargetThinGluino.weighted_vacuum
#print axioms TargetThinGluino.boxed
#print axioms TargetThinGluino.physical_vanish
