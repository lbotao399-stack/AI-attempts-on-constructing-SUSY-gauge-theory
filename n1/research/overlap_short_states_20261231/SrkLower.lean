import SrkClaim
import SrsEnd

/-!
# A lower bound on the Gram determinant uniform in the choice of completion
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

theorem lower : LowerClaim := by
  intro S G o pt der rf m n x r T V f B h d p
  let A : ℕ → Matrix (Fin m) (Fin m) ℂ := fun q =>
    Matrix.of fun i j => mixed S o (T q) (r q) (V i) (V j) (f i).f (f j).f
  have t := det_limit (A := A) (B := B) (fun i j => accurate h.grows (p i j))
  have hd := norm_pos_iff.mpr d
  filter_upwards [t.norm.eventually (lt_mem_nhds (half_lt_self hd))] with q l K
  have e : gram (scaledStates K (T q) (r q) V f) = A q := by
    ext i j : 2
    exact read_mixed pt der rf K (T q) (h.pos q) (V i) (V j) (f i) (f j)
  rw [independent_iff,e]
  exact ⟨l,norm_pos_iff.mp ((half_pos hd).trans l)⟩

#print axioms ShortSchedule.lower
end ShortSchedule
