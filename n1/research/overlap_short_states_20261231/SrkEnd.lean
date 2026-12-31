import SrkLower
import Recon.Proof.WordSpace

/-!
# Arbitrarily large minors force infinite dimension for each reconstruction
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace ShortSchedule

open MeanScaling SmoothProfiles LevelReadings
variable {m n : ℕ} {S : Schwinger} {G : Points} {o : Ops} {r x : ℕ → ℝ}

variable {T : ℕ → Components n} {V : Fin m → Label.dim n} {f : Fin m → PositiveTest}
variable {B : Matrix (Fin m) (Fin m) ℂ}

theorem infinite : InfiniteClaim := by
  intro P E a s h
  refine ⟨Recon.wordSpace s.S _ (E.o s) ⟨a.points s,a.trans s,a.rot s,a.der s,a.refl s,
    a.bound s⟩,?_⟩
  intro K c
  letI : FiniteDimensional ℂ K.H := c
  obtain ⟨n,x,r,T,V,f,B,g,d,p⟩ := h (finrank ℂ K.H + 1)
  obtain ⟨q,l⟩ := (lower (a.points s) (a.der s) (a.refl s) g d p).exists
  have b := (l K).2.fintype_card_le_finrank
  rw [Fintype.card_fin] at b
  exact (Nat.not_succ_le_self _) b

#print axioms ShortSchedule.infinite
end ShortSchedule
