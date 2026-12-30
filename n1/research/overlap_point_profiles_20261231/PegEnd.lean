import PegReflect
import Recon.Proof.TubeContinuation

/-!
# The boundary pairing is the original Euclidean point function
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace PointProfiles

open Recon
variable {M : Mixture} {S : Schwinger} {G : Points} {o : Ops}
variable {κ : ℝ → Test}
variable {A : ∀ k, (Fin k → M.T.L) → (Fin k → Fin 4 → ℂ) → M.T.U.smooth}

theorem core {T : Theory} (b : Fields T) (sp : T.U.SpectrumIn forwardCone) : Core T :=
  ⟨b.vacuum_norm,b.vacuum_trans,⟨b.field_bound,b.field_star,b.field_der,b.field_trans⟩,sp⟩

theorem joint : JointClaim := by
  intro M S G o κ A b hk a k m V W x y hx hy
  have h := core b.fields b.relativity.spectrum
  choose R c _ _ using boundary M.T h κ hk A a
  have e : (Fin.append (fun j : Fin k => M.T.star ((M.read ∘ V) j.rev))
      (M.read ∘ W)) = M.read ∘ labels o V W := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [labels,Function.comp_apply,Fin.append_left,b.star]
    · simp only [labels,Function.comp_apply,Fin.append_right]
  rw [pointPairing M.T h κ hk A a R c k m _ _ _ hx _ hy,e]
  have z : euclid (joined x y) ∈ tube (k+m) := by
    rw [join_euclid]
    exact Recon.Pairing.pair_tube hx hy
  refine (congrArg (R (k+m) (M.read ∘ labels o V W)) (join_euclid x y).symm).trans ?_
  exact (continues_unique (c _ (M.read ∘ labels o V W)) (b.continues _ (labels o V W)) z).trans
    (b.value _ _ _ (join_ordered hx hy))

#print axioms PointProfiles.core
#print axioms PointProfiles.joint
end PointProfiles
