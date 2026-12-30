import GaSource
import VaEnd

/-!
# Vacuum word invariance and compatibility of reflection imply the full Gram identity
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace SectorSymmetry
variable {T : Theory}

theorem transfer (s : Seed T) (V : T.L) (f : Test) (l m : List (T.L × Test)) :
    ⟪result T ((V,f)::l),result T m⟫_ℂ =
      ⟪result T l,result T ((T.star V,Deriv.cj f)::m)⟫_ℂ := by
  have h := s.field_star V f _ (Deriv.cj_apply f) (word T l T.Ω) (word T m T.Ω)
  simpa only [inner_conj_symm] using congrArg conj h

theorem from_words : RawClaim := by
  intro T M γ s a r
  constructor
  · intro h l k
    induction l with
    | nil => exact h
    | cons u l ih =>
      intro m b
      have t := k u (List.mem_cons_self ..)
      have c : Allowed T M ((T.star u.1,Deriv.cj u.2)::m) := by
        intro v hv
        rcases List.mem_cons.mp hv with rfl|p
        · exact ⟨a.star _ t.1,compact_star _ t.2⟩
        · exact b _ p
      have d := ih (fun p hp => k p (List.mem_cons_of_mem _ hp)) _ c
      change ⟪result T (changeLabels T γ l),result T ((γ (T.star u.1),Deriv.cj u.2)::
        changeLabels T γ m)⟫_ℂ = _ at d
      rw [r _ t.1] at d
      change ⟪result T ((γ u.1,u.2)::changeLabels T γ l),result T (changeLabels T γ m)⟫_ℂ =
        ⟪result T ((u.1,u.2)::l),result T m⟫_ℂ
      rw [transfer s,transfer s]
      exact d
  · intro h l k
    exact h [] (fun _ t => by simp at t) l k

#print axioms SectorSymmetry.transfer
#print axioms SectorSymmetry.from_words
end SectorSymmetry
