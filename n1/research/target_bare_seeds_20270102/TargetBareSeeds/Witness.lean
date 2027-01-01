import TargetBareSeeds.Dual

/-! Choose both lists at once, independently of all analytical data. The reflected list uses the same order inside each column. -/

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
variable {r : Y.R} {s : List (Term X.R)}
def Represents (h : IsBare X (mixtures F) ι) (k : IsBare Y (family p N F) κ)
    (r : Y.R) (s : List (Term X.R)) : Prop :=
  ∀ (c : SU2 → ℝ) (β : ℕ → ℕ → ℝ) (m : ℕ), IsCutoff c → (∀ i, 0 < p i) →
    Tendsto (fun n => (N m n : ℝ)) atTop atTop →
      Column Y c β m (embedSeed h k) r s

theorem representatives (r : Y.R) :
    ∃ s, Represents h k r s ∧ Represents h k (Y.θ • r) (s.map (dualTerm X)) := by
  obtain ⟨u,v,rfl⟩ := k.labels r
  obtain ⟨J,H,_⟩ := bareAdjointMap_of angleMatrix angleEntries angleGroup
  have e : BareReflected v (J v) := (H _ _).mpr rfl
  let l := paired v (J v)
  refine ⟨(X.b u,[]) :: roster ι v (Equiv.refl _) l,?_,?_⟩
  · intro c β m hc hp hN
    exact (target_column h k c β m u).add
      (packed_column h k hc hp hN β v (Equiv.refl _) l (paired_first v _)) hc
  · rw [smul_add,k.adjoint_target,k.adjoint _ _ e,List.map_cons,dual_roster h e]
    have d : dualTerm X (X.b u,[]) = (X.b (labelAdjoint u),[]) := by
      simp only [dualTerm,h.adjoint_target]
      rfl
    rw [d]
    intro c β m hc hp hN
    exact (target_column h k c β m (labelAdjoint u)).add
      (packed_column h k hc hp hN β (J v) reverseAxes l (paired_second v _)) hc

def terms (h : IsBare X (mixtures F) ι) (k : IsBare Y (family p N F) κ) (r : Y.R) : List (Term X.R) := (representatives h k r).choose

def duals (h : IsBare X (mixtures F) ι) (k : IsBare Y (family p N F) κ) (r : Y.R) : List (Term X.R) :=
  (terms h k (Y.θ • r)).map (dualTerm X)

theorem terms_valid (r : Y.R) : Represents h k r (terms h k r) :=
  (representatives h k r).choose_spec.1

theorem duals_valid (r : Y.R) : Represents h k r (duals h k r) := by
  have e : Represents h k (Y.θ • Y.θ • r) (duals h k r) :=
    (representatives h k (Y.θ • r)).choose_spec.2
  rw [← mul_smul, Y.θ_sq, one_smul] at e
  exact e

theorem terms_dual (r : Y.R) :
    duals h k (Y.θ • r) = (terms h k r).map (dualTerm X) := by
  rw [duals,← mul_smul,Y.θ_sq,one_smul]

end
end TargetBareSeeds

#print axioms TargetBareSeeds.Represents
#print axioms TargetBareSeeds.representatives
#print axioms TargetBareSeeds.terms
#print axioms TargetBareSeeds.duals
#print axioms TargetBareSeeds.terms_valid
#print axioms TargetBareSeeds.duals_valid
#print axioms TargetBareSeeds.terms_dual
