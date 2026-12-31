import LvlSum
import LvbEnd

/-!
# No finite list or rank condition on the limiting matrix is required as input
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace LocalVacuumTests

open SmoothProfiles LevelReadings VacuumTestsFree
open Function
variable {S : Schwinger} {G : Points} {o : Ops} {M : Mixture}
variable {U V : Label} {m n : ℕ} {w : Window} {O : Set E4} {x y : E4}
open PointProfiles Recon
variable {R : Reference} {J : Label.dim n →ₗ[ℂ] Label}
variable {d : ℕ}
open SectorMoments (Width)
open HeatLimit (Upper)
variable {a : Levels n}

theorem combine (h : Compare S o a R J O w d) (P : Fin m → Probe w)
    (l : ∀ i, Admissible O d (P i)) : Matches S o a R J P := by
  intro i j
  let W := SectorMoments.labels n i
  let V := SectorMoments.labels n j
  constructor
  · exact tendsto_finset_sum Finset.univ (fun u _ => (h i j (P u) (l u)).1)
  intro k
  let x := fun u v q => (fourAt S o a W V k (P u) (P v) q).re
  let b := fun u v => (fourRef R J W V k (P u) (P v)).re
  have z : Upper (fun q => ∑ u, ∑ v, x u v q) (∑ u, ∑ v, b u v) :=
    sum_upper Finset.univ (fun u q => ∑ v, x u v q) (fun u => ∑ v, b u v) fun u =>
      sum_upper Finset.univ (x u) (b u) (fun v => (h i j (P u) (l u)).2 k (P v) (l v))
  unfold LevelReadings.fourth
  simpa only [fourLevel,fourTest,Complex.re_sum,x,b,W,V,fourAt,fourRef] using z

theorem fixed_tests : LocalFixedClaim := by
  intro S o h n
  obtain ⟨a,R,J,O,w,d,op,ne,inc,b,e⟩ := h n
  obtain ⟨m,P,_,l,t⟩ := bounded_free op ne inc d b
  exact ⟨a,R,J,m,w,P,t,combine e P l⟩

theorem local_sectors : LocalSectorClaim := by
  intro P E k c h
  exact reference_sectors k c fun s => fixed_tests (h s)

#print axioms LocalVacuumTests.combine
#print axioms LocalVacuumTests.fixed_tests
#print axioms LocalVacuumTests.local_sectors
end LocalVacuumTests
