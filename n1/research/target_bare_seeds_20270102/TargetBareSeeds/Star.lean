import TargetBareSeeds.Mirror
import TargetBareSeeds.Roster
import TargetReconstruction.Auxiliary.Limit

/-! Canonical reflected words for the auxiliary comparison. The rotations of the temporary Ops are unused. -/

namespace TargetBareSeeds
noncomputable section
open Matrix Paper TargetReconstruction Filter Topology
open TargetProductBridge TargetReconstruction.Bounds
open scoped SchwartzMap
open TargetBareTransport
open TargetBareDifferences (D code family family_path family_reference Seeds)
open TargetBareClover (mixtures reference)
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X Y : RawArray p N Z} {ι : Bare →ₗ[ℂ] X.R} {κ : Bare →ₗ[ℂ] Y.R}
  {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ} {F : Seeds}
variable (h : IsBare X (mixtures F) ι) (k : IsBare Y (family p N F) κ)
open TargetBareDifferences (Axis Path)
variable {m : ℕ} {u w : Word Y.R} {f : Test}
open TargetReconstruction.Periodic
open scoped ComplexConjugate

/-- The adjoint from the raw action, packaged for the separation lemma. -/
def auxOps (X : RawArray p N Z) : Ops X.R where
  star :=
    { toFun := fun r => X.θ • r
      map_add' := smul_add _
      map_smul' := fun z r => (X.semilinear _ _ _).trans (by rw [X.θ_conj]) }
  rot := 1
  finite v := ⟨Submodule.span ℂ {v}, inferInstance, Submodule.mem_span_singleton_self v, fun _ _ h => h⟩
  polynomial v r := ⟨MvPolynomial.C (r v), fun _ _ => (MvPolynomial.eval_C _).symm⟩

def conjugate (X : RawArray p N Z) (e : X.R × Test) : X.R × Test :=
  (X.θ • e.1, mirrorT 3 e.2)

def starred (X : RawArray p N Z) (w : Word X.R) : Word X.R :=
  (w.map (conjugate X)).reverse

theorem reflected_word (X : RawArray p N Z) (w : Word X.R) :
    List.Forall₂ (fun e e' => e'.1 = X.θ • e.1 ∧ ∀ x, e'.2 (flip x) = conj (e.2 x))
      w (starred X w).reverse :=
  Periodic.Energy.reflected_rf (auxOps X) w

theorem starred_unique {w w' : Word X.R}
    (b : List.Forall₂ (fun e e' => e'.1 = X.θ • e.1 ∧ ∀ x, e'.2 (flip x) = conj (e.2 x))
      w w'.reverse) :
    w' = starred X w :=
  Periodic.Energy.eq_rf (o := auxOps X) b

theorem across {d : ℝ} (hd : 0 < d) {v w : Word X.R}
    (hv : Separate d v ∧ InHalf d v) (hw : Separate d w ∧ InHalf d w) :
    Separate d (starred X v ++ w) :=
  Auxiliary.separate hd hv hw (Periodic.Energy.reflected_rf (auxOps X) v)

theorem dual_lift (r : Y.R) (f : Test) :
    actions (duals h k (Y.θ • r)) (mirrorT 3 f) =
      (actions (terms h k r) f).map (conjugate X) := by
  simp only [actions, terms_dual, List.map_map, Function.comp_def, action,
    dualTerm, conjugate, test_mirror]

theorem sum_get {A B : Type} [AddCommMonoid B] (l : List A) (T : A → B) :
    (l.map T).sum = ∑ i : Fin l.length, T (l.get i) := by
  have e := List.sum_ofFn (f := T ∘ l.get)
  rw [← List.map_ofFn,List.ofFn_get] at e
  exact e

theorem commute_sum {A B : Type} (v : List A) (w : List B) (T : A → B → ℂ) :
    (v.map fun i => (w.map (T i)).sum).sum =
      (w.map fun j => (v.map fun i => T i j).sum).sum := by
  simp only [sum_get]
  exact Finset.sum_comm

end
end TargetBareSeeds

#print axioms TargetBareSeeds.auxOps
#print axioms TargetBareSeeds.conjugate
#print axioms TargetBareSeeds.starred
#print axioms TargetBareSeeds.reflected_word
#print axioms TargetBareSeeds.starred_unique
#print axioms TargetBareSeeds.across
#print axioms TargetBareSeeds.dual_lift
#print axioms TargetBareSeeds.sum_get
#print axioms TargetBareSeeds.commute_sum
