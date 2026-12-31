import ChargeSquare.Spectrum

/-! Transport through a linear map or pull back through an injection. -/

noncomputable section

open scoped Topology SchwartzMap ComplexConjugate InnerProductSpace
open GoT GoT.Theory LatticeGap LatticeDag

namespace ChargeSquare

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {R : Module.End ℂ V} {S : Module.End ℂ W} {s t : Set ℂ}

theorem push (f : V →ₗ[ℂ] W) (hf : ∀ v, S (f v) = f (R v)) {v} (h : Roots R s v) :
    Roots S s (f v) := by
  induction h with
  | zero => rw [map_zero]; exact .zero
  | @step v a ha _ ih =>
    apply Roots.step ha
    rwa [map_sub, map_smul, ← hf] at ih

theorem pull (f : V →ₗ[ℂ] W) (inj : Function.Injective f) (hf : ∀ v, S (f v) = f (R v))
    {w} (h : Roots S s w) {v} (e : w = f v) : Roots R s v := by
  induction h generalizing v with
  | zero =>
    rw [inj (show f v = f 0 by rw [← e, map_zero])]
    exact .zero
  | @step w a ha _ ih =>
    apply Roots.step ha
    apply ih
    rw [e, hf, map_sub, map_smul]

theorem shifted (f : V →ₗ[ℂ] W) {c : ℂ} (hf : ∀ v, S (f v) = c • f (R v))
    (hc : ∀ a ∈ s, c * a ∈ t) {v} (h : Roots R s v) : Roots S t (f v) := by
  induction h with
  | zero => rw [map_zero]; exact .zero
  | @step v a ha _ ih =>
    apply Roots.step (hc a ha)
    rw [hf, mul_smul, ← smul_sub, ← map_smul, ← map_sub]
    exact scale ih c

end ChargeSquare

#print axioms ChargeSquare.push
#print axioms ChargeSquare.pull
#print axioms ChargeSquare.shifted
