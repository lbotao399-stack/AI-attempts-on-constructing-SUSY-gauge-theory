import LvtUnique
import VfsEnd

/-!
# Continue the weak Euclidean identity throughout the positive tube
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
variable {κ : ℝ → Test}
variable {A : ∀ k, (Fin k → M.T.L) → (Fin k → Fin 4 → ℂ) → M.T.U.smooth}

theorem nearby (pt : PointClauses S G o) (b : Built S G o M) (hk : Kernels κ)
    (a : PointField M.T κ A) (op : IsOpen O) (inc : O ⊆ inside w) (h : Blind O w S o V)
    (hx : x ∈ O) (hy : y ∈ O) : atOne (M := M) A V x = atOne (M := M) A V y := by
  rw [← atom_eq b hk.1 a V (inc hx),← atom_eq b hk.1 a V (inc hy)]
  refine ext_inner_left ℂ fun u => both (F := fun z => ⟪u,atom κ 1 w (M.read V) M.T.Ω z⟫_ℂ)
    (continuous_const.inner (𝕜 := ℂ) (atom_cont b hk w V)) ?_ op inc hx hy
  letI : MeasurableSpace E4 := EuclideanSpace.instMeasurableSpaceReal (Fin 4)
  intro f sf
  obtain ⟨g,c⟩ := lifts hk f
  have e := inner_self_eq_zero.mp ((diagonal pt b hk.1 a c V V).symm.trans (h f sf))
  rw [← field_average b.fields b.relativity.spectrum hk.1 c zero_lt_one
    (M.read V) b.fields.vacuum_trans u,e,inner_zero_right]

theorem extend (a : PointField M.T κ A) (op : IsOpen O) (hx : x ∈ O) (ht : 0 < x 0)
    (e : ∀ y ∈ O, atOne (M := M) A V y = atOne (M := M) A V x)
    (hy : 0 < y 0) : atOne (M := M) A V y = atOne (M := M) A V x := by
  refine ext_inner_left ℂ fun u => ?_
  let L := M.read ∘ fun _ : Fin 1 => V
  refine euclidUnique 1 (tubeP 1) (tubeP_open 1) (Pairing.tubeP_convex 1)
    (fun z => ⟪u,(A 1 L z : M.T.H)⟫_ℂ) (fun _ => ⟪u,atOne (M := M) A V x⟫_ℂ)
    (a.hol 1 L u) (differentiableOn_const _) _ (positive_mem ht) ?_ (positive_mem hy)
  have t : Tendsto (fun z : Fin 1 → E4 => z 0) (𝓝 (fun _ => x)) (𝓝 x) :=
    (continuous_apply 0).tendsto _
  filter_upwards [t (op.mem_nhds hx)] with z hz
  have f : z = fun _ => z 0 := funext fun j => congrArg z (Subsingleton.elim j 0)
  exact (congrArg (fun q => ⟪u,(A 1 L (euclid q) : M.T.H)⟫_ℂ) f).trans
    (congrArg (fun p : M.T.H => ⟪u,p⟫_ℂ) (e _ hz))

#print axioms LocalVacuumTests.nearby
#print axioms LocalVacuumTests.extend
end LocalVacuumTests
