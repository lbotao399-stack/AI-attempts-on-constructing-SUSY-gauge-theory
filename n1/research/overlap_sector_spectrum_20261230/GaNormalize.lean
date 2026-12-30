import GaTests
import WtEnd

/-!
# The full weak commutant and its weak closure on the invariant space are normalized
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace SectorSymmetry
variable {T : Theory}

open InvariantClosure

variable {M : Submodule ℂ T.L} {γ : T.L → T.L} {G : T.H ≃ₗᵢ[ℂ] T.H}

theorem act_four (h : Total T M) (d : Fourth T M γ) (m : Implements T M γ G)
    (B : T.H →L[ℂ] T.H) : act T G (act T G (act T G (act T G B))) = B := by
  have q (v : T.H) : G (G (G (G v))) = v :=
    fourth (B := G.toContinuousLinearEquiv.toContinuousLinearMap) h d m v
  apply ContinuousLinearMap.ext
  intro v
  conv_lhs => arg 2; rw [← q v]
  rw [conjugate,conjugate,conjugate,conjugate,q]

theorem cyclic_iff (h : Total T M) (d : Fourth T M γ) (m : Implements T M γ G)
    (P : (T.H →L[ℂ] T.H) → Prop) (b : ∀ B, P B → P (act T G B)) (B : T.H →L[ℂ] T.H) :
    P (act T G B) ↔ P B := by
  refine ⟨fun k => ?_,b _⟩
  have r := b _ (b _ (b _ k))
  rwa [act_four h d m] at r

theorem conjugate_lift (s : Seed T) (g : Graded T) (a : Stable T M)
    (h : Total T M) (d : Fourth T M γ) (m : Implements T M γ G)
    {z B : T.H →L[ℂ] T.H} (l : Lifts T z B) : Lifts T (act T G z) (act T G B) := by
  refine ⟨conjugate_single s g a h d m l.1,?_⟩
  intro v k
  obtain ⟨v,rfl⟩ := G.surjective v
  rw [conjugate,conjugate,l.2 v ((stable s h m).mp k)]

theorem conjugate_corner (s : Seed T) (g : Graded T) (a : Stable T M)
    (h : Total T M) (d : Fourth T M γ) (m : Implements T M γ G)
    {z : T.H →L[ℂ] T.H} (l : Corner T z) : Corner T (act T G z) := by
  obtain ⟨B,⟨p,_⟩,_⟩ := isometry s z l
  have e : act T G z = VacuumCorner.restrict T (act T G B) := by
    apply ContinuousLinearMap.ext
    intro v
    obtain ⟨v,rfl⟩ := G.surjective v
    change act T G z (G v) = act T G B (proj T (G v))
    rw [conjugate,← project_eq s h m (canonical T),conjugate,agree l p]
  rw [e]
  exact restricted s (conjugate_single s g a h d m p.1)

theorem normalize : NormalClaim := by
  intro T M γ s g a h d G m B
  have q := cyclic_iff h d m (Corner T) (fun _ => conjugate_corner s g a h d m) B
  refine ⟨cyclic_iff h d m (Single T) (fun _ => conjugate_single s g a h d m) B,q,
    fun E p => ?_,fun _ => conjugate_lift s g a h d m,state m B⟩
  exact (closure_exact s g E p _).1.symm.trans (q.trans (closure_exact s g E p B).1)

#print axioms SectorSymmetry.act_four
#print axioms SectorSymmetry.cyclic_iff
#print axioms SectorSymmetry.conjugate_lift
#print axioms SectorSymmetry.conjugate_corner
#print axioms SectorSymmetry.normalize
end SectorSymmetry
