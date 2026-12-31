import ChargeLimit.ChartReading

/-! Select a countable set of comparisons before seeing any lattice
data. Density is taken jointly in the two configurations and their
coefficient arrays, including the crossed sign. -/
noncomputable section
open Paper Filter Set
open scoped Topology
namespace ChargeLimit.Rotation
open Ordered Reconstruction
variable {k : ℕ} {L : Regulators} {D : Data}

abbrev Comparisons (k : ℕ) := Set (Reading k × Reading k)

def probes (R : Comparisons k) : Set ↥R := (TopologicalSpace.exists_countable_dense ↥R).choose

theorem probes_countable (R : Comparisons k) : (probes R).Countable :=
  (TopologicalSpace.exists_countable_dense ↥R).choose_spec.1

theorem probes_dense (R : Comparisons k) : Dense (probes R) :=
  (TopologicalSpace.exists_countable_dense ↥R).choose_spec.2

def Compares (L : Regulators) (R : Comparisons k) : Prop :=
  ∀ p ∈ probes R, Matches L p.val.1 p.val.2

def EqualValues (D : Data) (R : Comparisons k) : Prop :=
  ∀ v w, (v,w) ∈ R → value D v = value D w

theorem compares_iff (hc : L.Converges) (hd : Ordered.Regular L.table) (R : Comparisons k) :
    Compares L R ↔ EqualValues L.table R := by
  constructor
  · intro h v w hw
    let S : Set ↥R := {p | value L.table p.val.1 = value L.table p.val.2}
    have hs : IsClosed S := isClosed_eq
      ((value_continuous hd).comp (continuous_fst.comp continuous_subtype_val))
      ((value_continuous hd).comp (continuous_snd.comp continuous_subtype_val))
    have he : probes R ⊆ S := fun p hp => (matches_iff hc hd _ _).mp (h p hp)
    exact closure_minimal he hs ((probes_dense R) ⟨(v,w),hw⟩)
  exact fun h p _ => (matches_iff hc hd _ _).mpr (h _ _ p.property)

def single (l : Fin k → Paper.Field) (x : ↥(chamber k)) : Reading k :=
  open Classical in (x, fun m => if l=m then 1 else 0)

@[simp] lemma value_single (D : Data) (l : Fin k → Paper.Field) (x : ↥(chamber k)) :
    value D (single l x) = D.point l x.val := by
  simp [value,single]

def turned (l : Fin k → Paper.Field) (θ : ℝ) (σ : Fin k → Fin k)
    (x : Points k) (h : rotate θ ∘ x ∘ σ ∈ chamber k) (a : ℂ) : Reading k :=
  (⟨_,h⟩,fun m => a * Wedge.weight (angle θ) l m)

lemma value_turned (D : Data) (l : Fin k → Paper.Field) (θ : ℝ) (σ : Fin k → Fin k)
    (x : Points k) (h : rotate θ ∘ x ∘ σ ∈ chamber k) (a : ℂ) :
    value D (turned l θ σ x h a) = a * rotated D l θ σ x := by
  simp only [value,turned,rotated,Finset.mul_sum,mul_assoc]

end ChargeLimit.Rotation
