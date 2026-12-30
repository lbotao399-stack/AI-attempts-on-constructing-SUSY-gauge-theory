import TubPair
import Recon.Proof.TubeFunction

/-!
# Averaging continued functions without charge assumptions
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open scoped NNReal ENNReal
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors
open TopologicalSpace
namespace ReconstructedSectors
variable {T : Theory}

theorem tubes : TubeClaim := by
  classical
  intro T D h s a d
  letI : MeasurableSpace E4 := EuclideanSpace.instMeasurableSpaceReal (Fin 4)
  choose Ψ r using Recon.tubeFunction
  let good (x : D.Λ) := Fields (D.F x).theory ∧ (D.F x).U.SpectrumIn forwardCone
  have e (x : D.Λ) (k : ℕ) (V : Fin k → T.L) :
      ∃ (G : (Fin k → Fin 4 → ℂ) → ℂ) (Φ : 𝓢(Fin k → E4, ℂ) →L[ℂ] (D.F x).H),
        good x → Continues (D.F x).theory V G ∧ IsSmearing (D.F x).theory V Φ ∧
        ∀ f, TimeOrdered f → ∫ y, G (euclid y) * ∏ j, f j (y j) =
          ⟪((D.F x).Ω : (D.F x).H), Φ (Ψ k f)⟫_ℂ := by
    by_cases b : good x
    · obtain ⟨Φ,p⟩ := SchwartzKernel.jointSmearing (D.F x).theory b.1 k V
      obtain ⟨G,q,l⟩ := r k (D.F x).theory b.1 b.2 V Φ p
      exact ⟨G,Φ,fun _ => ⟨q,p,l⟩⟩
    · exact ⟨0,0,fun j => (b j).elim⟩
  choose G Φ b using e
  refine ⟨G,d.mono fun x z k V => (b x k V z).1,?_⟩
  intro k V W m f t
  obtain ⟨B,p⟩ := SchwartzKernel.jointSmearing T h k V
  obtain ⟨W',m',l⟩ := r k T h s V B p
  have j : Smear D (B (Ψ k f)) (fun x => Φ x k V (Ψ k f)) :=
    ⟨k,V,Ψ k f,B,fun x => Φ x k V,p,d.mono (fun x z => (b x k V z).2.1),rfl,fun _ => rfl⟩
  have u := pair_limit h a (d.mono fun _ z => z.1) vacuum_approx (approximate j)
  have q : (fun x => ∫ y, G x k V (euclid y) * ∏ j, f j (y j)) =ᵐ[D.μ]
      fun x => ⟪((D.F x).Ω : (D.F x).H), Φ x k V (Ψ k f)⟫_ℂ :=
    d.mono fun x z => (b x k V z).2.2 f t
  exact ⟨u.1.congr q.symm,(integral_congr_ae q).trans (u.2.trans
    ((l f t).symm.trans (corr_unique m' m t)))⟩

theorem continuation : LatticeGap.SectorContinuation := by
  intro T _ o D d
  exact tubes o.fields o.relativity.spectrum d.average
    (d.operators.mono fun _ z => ⟨z.fields,z.relativity.spectrum⟩)

#print axioms ReconstructedSectors.tubes
#print axioms ReconstructedSectors.continuation
end ReconstructedSectors
