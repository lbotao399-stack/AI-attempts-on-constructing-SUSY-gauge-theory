import HspBound
import Recon.Proof.ProductFunction

/-!
# Approximating vectors from any finite Schwartz word by compact packets
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace SectorMoments

variable {T : Theory} {D : Decomposition T}
variable {v : T.H} {w : ∀ x, (D.F x).H}

theorem word_approx (h : Fields T) (d : Decomposes D) (l : List (T.L × Test)) :
    Approx D (word (whole T) l) (fun a => (word (D.F a) l : (D.F a).H)) := by
  let k := l.length
  let V := fun i : Fin k => (l.get i).1
  let f := fun i : Fin k => (l.get i).2
  obtain ⟨P,p⟩ := Recon.productFunction k f
  have val (F : Sector T) (Φ : 𝓢(Fin k → E4, ℂ) →L[ℂ] F.H)
      (hf : IsSmearing F.theory V Φ) : Φ P = (word F l : F.H) := by
    have z : (List.ofFn fun j => F.field (V j) (f j)) =
        l.map (fun p => F.field p.1 p.2) := by
      conv_rhs => rw [← List.ofFn_get l,List.map_ofFn]
      rfl
    rw [hf f P p]
    change ((List.ofFn fun j => F.field (V j) (f j)).prod F.Ω : F.H) = _
    rw [z]
    rfl
  obtain ⟨Φ,y⟩ := SchwartzKernel.jointSmearing T h k V
  have ex (x : D.Λ) : ∃ Ψ : 𝓢(Fin k → E4, ℂ) →L[ℂ] (D.F x).H,
      Fields (D.F x).theory → IsSmearing (D.F x).theory V Ψ := by
    by_cases a : Fields (D.F x).theory
    · obtain ⟨Ψ,b⟩ := SchwartzKernel.jointSmearing _ a k V
      exact ⟨Ψ,fun _ => b⟩
    exact ⟨0,fun t => (a t).elim⟩
  choose Ψ r using ex
  have u : Smear D (word (whole T) l) (fun x => Ψ x P) :=
    ⟨k,V,P,Φ,Ψ,y,(good_fields d).mono r,val (whole T) _ y,fun _ => rfl⟩
  obtain ⟨X,g,b,e⟩ := ReconstructedSectors.approximate u
  refine ⟨X,g,b,?_⟩
  filter_upwards [e,good_fields d] with x t a
  rw [← val (D.F x) (Ψ x) (r x a)]
  exact t

#print axioms SectorMoments.word_approx
end SectorMoments
