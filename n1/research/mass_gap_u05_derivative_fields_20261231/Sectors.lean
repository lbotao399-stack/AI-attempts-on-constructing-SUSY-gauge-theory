import DerivativeFields.ColumnRank

/-! # Finite tests in individual sectors -/

noncomputable section
namespace DerivativeFields
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000

open Filter Topology Function MeasureTheory GoT LatticeGap
open LatticeDag LatticeDag.FieldNodes LatticeDag.Ordered LatticeDag.OneMap
variable {tr : Trajectory} {R : Renormalization tr} {k n : ℕ} {μ : Fin 4}
variable {G : Points} {o : Ops} {V : Label}
open scoped ContDiff
open LatticeGap.Xi LatticeDag.Xi
variable {f : Fin k → Test} {x : Fin k → E4} {j : Fin k}
variable {P : Programme} {E : Euclid P} {R' : Renormalization P.tr}
variable {s : Selection P.R} {D : Module.End ℂ Label}
open Module
variable {d : ℕ → ℕ}
open GoT.Theory
open scoped InnerProductSpace
variable {M : Mixture} {S : Sector M.T}

/-! Finite readings of fields in a sector on test functions of integral zero. -/

structure Sensor (M : Mixture) (S : Sector M.T) where
  f : Test
  zero : ∫ x, f x = 0
  v : S.H

def sensor (M : Mixture) (S : Sector M.T) (a : Sensor M S) : Dual ℂ Label :=
  (innerₛₗ ℂ a.v) ∘ₗ S.U.smooth.subtype ∘ₗ LinearMap.applyₗ S.Ω ∘ₗ
    LinearMap.applyₗ a.f ∘ₗ S.field ∘ₗ M.read

theorem sensor_apply (a : Sensor M S) (V : Label) :
    sensor M S a V = ⟪a.v, (S.field (M.read V) a.f S.Ω : S.H)⟫_ℂ := rfl

def sensorRow (M : Mixture) (S : Sector M.T) (n : ℕ) (a : Sensor M S) :
    Dual ℂ (Label.dim n) :=
  (sensor M S a).comp (Label.dim n).subtype

/-- A nonzero square minor at one finite family of tests in this sector.
The tests and labels can depend on the sector and level. -/
def Detects (M : Mixture) (S : Sector M.T) : Prop :=
  ∀ n, ∃ (u : Fin (freeSize n) → Sensor M S) (w : Fin (freeSize n) → Label.dim n),
    (square (sensorRow M S n) u w).det ≠ 0

def Detected (P : Programme) : Prop :=
  ∀ s, EnergyZero (P.limit s).T → ∀ D : Decomposition (P.limit s).T, Decomposes D →
    ∀ᵐ a ∂D.μ, Detects (P.limit s) (D.F a)

/-! Identification of the null space from a single nonsingular square at each level. -/

def blind (M : Mixture) (S : Sector M.T) := LinearMap.ker (LinearMap.pi (sensor M S))

theorem kernel_le (M : Mixture) (S : Sector M.T) :
    LinearMap.ker M.read ≤ blind M S := by
  intro V h
  apply LinearMap.mem_ker.mpr
  funext a
  change sensor M S a V = 0
  simp [sensor_apply, LinearMap.mem_ker.mp h]

theorem sensor_count (M : Mixture) (S : Sector M.T) (n : ℕ) :
    size (sensorRow M S n) + finrank ℂ ↥(blind M S ⊓ Label.dim n) =
      finrank ℂ (Label.dim n) := by
  have he : LinearMap.ker (LinearMap.pi (sensorRow M S n)) =
      (blind M S ⊓ Label.dim n).comap (Label.dim n).subtype := by
    ext x
    rw [Submodule.mem_comap, Submodule.mem_inf, Submodule.coe_subtype,
      and_iff_left x.property, blind, LinearMap.mem_ker, LinearMap.mem_ker]
    rfl
  have e := (LinearMap.pi (sensorRow M S n)).finrank_range_add_finrank_ker
  rw [he, (Submodule.comapSubtypeEquivOfLe
    (show blind M S ⊓ Label.dim n ≤ Label.dim n from inf_le_right)).finrank_eq] at e
  exact e

theorem detects_iff :
    Detects M S ↔ ∀ n, finrank ℂ ↥(blind M S ⊓ Label.dim n) ≤
      finrank ℂ ↥(freeNull ⊓ Label.dim n) := by
  refine forall_congr' fun n => ?_
  have e := sensor_count M S n
  constructor
  · rintro ⟨u,w,h⟩
    have a := square_bound h
    unfold freeSize at a
    omega
  intro a
  have h : freeSize n ≤ size (sensorRow M S n) := by unfold freeSize; omega
  obtain ⟨u,w,-,hw⟩ := square_iff.mp h
  exact ⟨u,w,hw⟩

theorem Detects.ker (h : Detects M S)
    (le : ∀ n, finrank ℂ ↥(freeNull ⊓ Label.dim n) ≤
      finrank ℂ ↥(LinearMap.ker M.read ⊓ Label.dim n)) : blind M S = LinearMap.ker M.read := by
  apply le_antisymm _ (kernel_le M S)
  intro V hv
  obtain ⟨n,hn⟩ := exists_dim V
  have e := Submodule.eq_of_le_of_finrank_le (inf_le_inf_right (Label.dim n) (kernel_le M S))
    ((detects_iff.mp h n).trans (le n))
  have m : V ∈ LinearMap.ker M.read ⊓ Label.dim n := by rw [e]; exact ⟨hv,hn⟩
  exact m.1

/-! From the finite readings to the two sector requirements. -/

theorem Detects.no_number (h : Detects M S)
    (le : ∀ n, finrank ℂ ↥(freeNull ⊓ Label.dim n) ≤
      finrank ℂ ↥(LinearMap.ker M.read ⊓ Label.dim n)) (onto : Surjective M.read) :
    NoNumber S.theory := by
  intro V c e
  obtain ⟨W,rfl⟩ := onto V
  have z : W ∈ blind M S := by
    apply LinearMap.mem_ker.mpr
    funext p
    change sensor M S p W = 0
    rw [sensor_apply]
    have a : S.field (M.read W) p.f S.Ω = 0 := by
      simpa only [p.zero, mul_zero, zero_smul] using e p.f S.Ω
    rw [a]
    simp
  rwa [h.ker le, LinearMap.mem_ker] at z

theorem no_number_injective {T : Theory} (h : NoNumber T) (f : LatticeGap.Fields T) :
    FieldInjective T := by
  intro V z
  apply h V 0
  intro g v
  simp [field_zero f V z]

theorem sectors (l : LatticeFacts P E) (c : FieldNodes.ClosedLeaves) (ch : Chosen P E)
    (fe : FieldEquations P E) (h : Detected P) : P.FieldsInSectors := by
  intro s hs D hD
  have b := built l c ch s
  have le : ∀ n, finrank ℂ ↥(freeNull ⊓ Label.dim n) ≤
      finrank ℂ ↥(LinearMap.ker (P.limit s).read ⊓ Label.dim n) :=
    fun n => by rw [b.ker]; exact fe s n
  filter_upwards [h s hs D hD, hD.operators] with a ha op
  have e := ha.no_number le b.onto
  exact ⟨e, no_number_injective e op.fields⟩

#print axioms DerivativeFields.Sensor
#print axioms DerivativeFields.sensor
#print axioms DerivativeFields.sensor_apply
#print axioms DerivativeFields.sensorRow
#print axioms DerivativeFields.Detects
#print axioms DerivativeFields.Detected
#print axioms DerivativeFields.blind
#print axioms DerivativeFields.kernel_le
#print axioms DerivativeFields.sensor_count
#print axioms DerivativeFields.detects_iff
#print axioms DerivativeFields.Detects.ker
#print axioms DerivativeFields.Detects.no_number
#print axioms DerivativeFields.no_number_injective
#print axioms DerivativeFields.sectors

end DerivativeFields
end
