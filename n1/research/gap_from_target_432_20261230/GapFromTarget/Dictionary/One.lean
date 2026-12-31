import GapFromTarget.Dictionary.OneProfile
import GapFromTarget.Dictionary.OneParity
import GapFromTarget.Dictionary.OneLimit
import GapFromTarget.Dictionary.OneLocal

/-!
# One localized charge

For the profile `η (t) b (x / (R + 1))` the graded commutator of the current with a local field does not depend on `R` when `R` is large: the difference of two
profiles is spacelike to the field. So it equals its limit, the graded commutator with the charge.
-/

noncomputable section
open Complex MeasureTheory Filter Matrix GoT GoT.Theory
open Paper (Space Field IsChargeSequence)
open TargetReconstruction (Ops Wightman Regular ChargeLaws TargetLabels unit current)
open LatticeGap LatticeDag.Action
open scoped Topology InnerProductSpace SchwartzMap ContDiff ComplexConjugate

namespace GapFromTarget.Dictionary.Sector

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {d : Fin 4 → V →ₗ[ℂ] V} {δ δstar : Fin 2 → V →ₗ[ℂ] V} {F : TargetReconstruction.Theory V}
  (S : Sector o d δ δstar F) (j : (Field → ℂ) →ₗ[ℂ] V) (N : Names V)

private theorem neg_bracket {A : Type} [Ring A] {a b c d : A} (h : a * b - c * a = d) :
    -a * b - c * -a = -d := by
  rw [neg_mul, mul_neg, neg_sub_neg, ← neg_sub, h]

private theorem act_bracket (J v w : V) (g h : Test)
    (eq : ∀ χ, F.field J (pull g) (F.field v (pull h) χ) -
      F.field (o.par v) (pull h) (F.field J (pull g) χ) = F.field w (pull h) χ) :
    S.act (S.null.mkQ J) g * S.act (S.null.mkQ v) h -
      S.act (S.null.mkQ (o.par v)) h * S.act (S.null.mkQ J) g = S.act (S.null.mkQ w) h := by
  have ap (u : V) (k : Test) (ψ : F.domain) :
      S.act (S.null.mkQ u) k (S.e ψ) = S.e (F.field u (pull k) ψ) :=
    S.move_apply (S.smeared u (pull k)) ψ
  apply LinearMap.ext
  intro χ
  obtain ⟨ψ,rfl⟩ := S.e.surjective χ
  rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, ap, ap, ap, ap, ap,
    ← map_sub,eq]

theorem one {o' : Ops (Field → ℂ)} {z y : ℂ} (hl : TargetLabels o o' j)
    (current_eq : ∀ α, N.J 0 α - j (current z y 3 (Fin.castAdd 2 α)) ∈ S.null)
    (charge : ∀ α h, IsChargeSequence h → ∀ ψ ∈ F.words Set.univ, ∀ χ ∈ F.words Set.univ,
      Tendsto (fun R => ⟪(ψ : F.H), F.field (j (current z y 3 (Fin.castAdd 2 α))) (h R) χ⟫_ℂ) atTop (𝓝 ⟪(ψ : F.H), S.Q α χ⟫_ℂ)) :
    LocalStress.OneWard (S.theory j N) := by
  intro ρ τ r hp tp m η sm cs sl n
  obtain ⟨g,seq,real,compact,off,onBall⟩ := one_profile (r := r) (by linarith) η sm cs sl n
  refine ⟨g 0, compact 0, off 0, onBall 0, ?_⟩
  intro v h _ hd α
  obtain ⟨v,rfl⟩ := S.null.mkQ_surjective v
  have sep (R : ℕ) : Spacelike (g R - g 0) h :=
    LocalStress.exterior hd m (fun x t => (off R x t).trans (off 0 x t).symm)
      (fun x p => (onBall R x p).trans (onBall 0 x p).symm)
  let J := j (current z y 3 (Fin.castAdd 2 α))
  have eq : S.null.mkQ (N.J 0 α) = S.null.mkQ J := by
    rw [← sub_eq_zero, ← map_sub]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (current_eq α)
  have eqb : S.null.mkQ (o.star (N.J 0 α)) = S.null.mkQ (o.star J) :=
    congrArg (S.theory j N).star eq
  obtain ⟨odd,oddb⟩ := current_odd j hl z y (Fin.castAdd 2 α)
  have lim := charge α _ seq
  constructor
  · change S.act (S.null.mkQ (N.J 0 α)) (g 0) * S.act (S.null.mkQ v) h -
      S.act (S.null.mkQ (o.par v)) h * S.act (S.null.mkQ (N.J 0 α)) (g 0) =
      S.act (S.null.mkQ (δ α v)) h
    rw [eq]
    exact S.act_bracket J v (δ α v) (g 0) h
      (S.one_limit J v (δ α v) (S.Q α) (fun R => pull (g R)) (pull h)
        lim (S.charges.variation α v (pull h)) (fun R => S.one_fixed J v odd (sep R)))
  · change S.act (-(sg 0 • S.null.mkQ (o.star (N.J 0 α)))) (g 0) * S.act (S.null.mkQ v) h -
      S.act (S.null.mkQ (o.par v)) h * S.act (-(sg 0 • S.null.mkQ (o.star (N.J 0 α)))) (g 0) =
      S.act (-S.null.mkQ (δstar α v)) h
    rw [eqb, show sg 0 = 1 by rfl, one_smul, map_neg, map_neg,
      LinearMap.neg_apply, LinearMap.neg_apply]
    exact neg_bracket (A := Module.End ℂ (rep S.wightman).smooth) (S.act_bracket (o.star J) v (δstar α v) (g 0) h
      (S.one_limit (o.star J) v (δstar α v) (S.Qstar α) (fun R => pull (g R)) (pull h)
        (S.star_limit α J _ real lim) (S.charges.variation_star α v (pull h))
        (fun R => S.one_fixed (o.star J) v oddb (sep R))))

end GapFromTarget.Dictionary.Sector
