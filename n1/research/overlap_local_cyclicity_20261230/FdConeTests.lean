import FdConeClaim
import ToVTTensor
import ToVPMean

/-!
# A bounded diagonal on separated boxes follows from the Euclidean two-point profile
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue InsertionEstimate WordEstimate ChiralValues
open scoped NNReal
open WordShift
namespace FieldReconstruction
variable {T : Theory} {I : Type} {n : ℕ} {E : I → T.H} {K : I → I → ℂ} {b : I} {D : Set I}
variable {g : (Fin n → E4) → ℂ} {X : Set (Fin n → E4)} {H : I → (Fin n → E4) → ℂ} {M : ℝ}

open OSInsertion

theorem doubled_box {h : Fin n → Test} (a : Ordinary X h) :
    Bump (X ×ˢ X) (fun y => tensor h y.1 * tensor h y.2) := by
  have b := tensor_bump a
  refine ⟨(b.cont.comp continuous_fst).mul (b.cont.comp continuous_snd),
    fun y => mul_nonneg (b.pos _) (b.pos _),?_,?_⟩
  · intro y hy
    have l := mul_ne_zero_iff.mp (show tensor h y.1 * tensor h y.2 ≠ 0 from hy)
    exact ⟨b.supp l.1,b.supp l.2⟩
  change (∫ y : (Fin n → E4) × (Fin n → E4), tensor h y.1 * tensor h y.2
    ∂(volume.prod volume)) = 1
  rw [integral_prod_mul,b.unit,one_mul]

theorem cone_pair_bound {Y : Type} [MeasureSpace Y] [MetricSpace Y] [OpensMeasurableSpace Y]
    [IsFiniteMeasureOnCompacts (volume : Measure Y)] [SecondCountableTopology Y]
    [SFinite (volume : Measure Y)] {W : Set Y} {Z : Y × Y → ℂ} {p : Y × Y → ℝ}
    (k : IsCompact W) (t : Bump (W ×ˢ W) p) (d : ContinuousOn Z (W ×ˢ W))
    (m : ∀ y ∈ W ×ˢ W, ‖Z y‖ ≤ M) : ‖OSInsertion.average p Z‖ ≤ M :=
  size_avg (k.prod k) t d (fun y hy => m y (t.supp hy))

theorem cone_from_tests : ConeFromTestsClaim := by
  intro I n K D b g U X H Z d p r
  obtain ⟨M,m⟩ := (d.compact.prod d.compact).exists_bound_of_continuousOn d.pair
  refine ⟨n,g,X,H,√M,d.compact,d.weight,d.inside,p,d.entry,d.original,?_⟩
  intro h a q
  refine ⟨U h,r h a q,?_,fun i => d.one i h a⟩
  apply Real.sqrt_le_sqrt
  refine (Complex.re_le_norm _).trans ?_
  rw [d.two h h a a]
  have t := doubled_box a
  exact cone_pair_bound d.compact t d.pair m

#print axioms FieldReconstruction.doubled_box
#print axioms FieldReconstruction.cone_pair_bound
#print axioms FieldReconstruction.cone_from_tests
end FieldReconstruction
