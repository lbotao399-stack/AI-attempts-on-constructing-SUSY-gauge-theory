import TargetBareDifferences.Splice

/-! Treat turns and the antilinear, product-reversing adjoint using the same additive relation. -/

namespace TargetBareDifferences
noncomputable section
open Matrix Paper TargetReconstruction

open scoped ComplexConjugate

abbrev SpinRead := Gluinos →+ Gluinos

def related (M : Mat) (τ : SpinRead) (v v' : Bare) : Prop :=
  ∀ U V, PulledBack M U V → v'.val U = τ (v.val V)

def respects (M : Mat) (τ : SpinRead) (H : End) : Prop :=
  ∀ {v v'}, related M τ v v' → related M τ (H v) (H v')

structure Compatible (M : Mat) (τ : SpinRead) : Prop where
  scalar : ∀ c : ℂ, conj c = c → ∀ v, τ (c • v) = c • τ v
  shift : ∀ z v, τ (moveOdd z v) = moveOdd (M *ᵥ z) (τ v)

variable {M : Mat} {τ : SpinRead} {a b c d : Bare}

theorem plus_rel (h : related M τ a b) (j : related M τ c d) :
    related M τ (a+c) (b+d) := by
  intro U V hv
  change b.val U + d.val U = τ (a.val V + c.val V)
  rw [h U V hv, j U V hv, map_add]

theorem minus_rel (h : related M τ a b) (j : related M τ c d) :
    related M τ (a-c) (b-d) := by
  intro U V hv
  change b.val U - d.val U = τ (a.val V - c.val V)
  rw [h U V hv, j U V hv, map_sub]

theorem scale_rel (r : ℂ) (hr : conj r = r) (e : Compatible M τ) (h : related M τ a b) :
    related M τ (r • a) (r • b) := by
  intro U V hv
  change r • b.val U = τ (r • a.val V)
  rw [h U V hv, e.scalar r hr]

def evalAt (U : Links) : Bare →+ Gluinos :=
  (Pi.evalAddMonoidHom (fun _ : Links => Gluinos) U).comp Bare.val.toAddMonoidHom

theorem paired_sum {f g : Path → Bare} (σ : Equiv.Perm Path)
    (a : Function.HasFiniteSupport f) (b : Function.HasFiniteSupport g)
    (h : ∀ w, related M τ (f w) (g (σ w))) :
    related M τ (∑ᶠ w, f w) (∑ᶠ w, g w) := by
  intro U V hv
  change evalAt U (∑ᶠ w, g w) = (τ.comp (evalAt V)) (∑ᶠ w, f w)
  rw [map_finsum _ b, map_finsum _ a, ← finsum_comp_equiv σ]
  exact finsum_congr fun w => h w U V hv

theorem assembled_rel (g : Frame M) {F G : Path → End}
    (hh : ∀ w, related M τ (F w (part w a)) (G (rotatePath g w) (part (rotatePath g w) b))) :
    related M τ (assemble F a) (assemble G b) :=
  paired_sum (rotatePath g) (images_finite F a) (images_finite G b) hh

end
end TargetBareDifferences

#print axioms TargetBareDifferences.SpinRead
#print axioms TargetBareDifferences.related
#print axioms TargetBareDifferences.respects
#print axioms TargetBareDifferences.Compatible
#print axioms TargetBareDifferences.plus_rel
#print axioms TargetBareDifferences.minus_rel
#print axioms TargetBareDifferences.scale_rel
#print axioms TargetBareDifferences.evalAt
#print axioms TargetBareDifferences.paired_sum
#print axioms TargetBareDifferences.assembled_rel
