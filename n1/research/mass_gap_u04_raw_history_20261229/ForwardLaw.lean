import XuGap.ActualFiniteSU2OverlapU01
import XuGap.ForwardRepair

/-!
# Chronological records with an exact projection to the first bare array

The history type may change at each draw. A deterministic branch may
read the entire record, including any earlier draws.
-/

noncomputable section
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 (Config linkMeasure)
namespace XuGap.Forward

structure Law (N : ℕ) (S : Type) [MeasurableSpace S] where
  μ : Measure S
  bare : S → Config N
  measurable : Measurable bare
  projection : μ.map bare = linkMeasure N

end XuGap.Forward
namespace XuGap.Forward.Law

variable {N : ℕ} {S T : Type} [MeasurableSpace S] [MeasurableSpace T]

def start (N : ℕ) : Law N (Config N) :=
  ⟨linkMeasure N,id,measurable_id,Measure.map_id⟩

variable (H : Law N S)

theorem probability : IsProbabilityMeasure H.μ := by
  haveI : IsProbabilityMeasure (linkMeasure N) := by
    unfold linkMeasure
    infer_instance
  have h := congrArg (fun μ : Measure (Config N) => μ Set.univ) H.projection
  simp only [Measure.map_apply H.measurable MeasurableSet.univ,Set.preimage_univ,
    measure_univ] at h
  exact ⟨h⟩

def extend (ν : Measure (S × T)) (h : ν.map Prod.fst = H.μ) : Law N (S × T) where
  μ := ν
  bare := H.bare ∘ Prod.fst
  measurable := H.measurable.comp measurable_fst
  projection := by rw [← Measure.map_map H.measurable measurable_fst,h,H.projection]

def draw (ν : Measure T) [IsProbabilityMeasure ν] : Law N (S × T) :=
  H.extend (H.μ.prod ν) (by rw [Measure.map_fst_prod,measure_univ,one_smul])

def record (f : S → T) (hf : Measurable f) (u : T → Config N) (hu : Measurable u)
    (h : u ∘ f = H.bare) : Law N T where
  μ := H.μ.map f
  bare := u
  measurable := hu
  projection := by rw [Measure.map_map hu hf,h,H.projection]

def remember (f : S → T) (hf : Measurable f) : Law N (S × T) :=
  H.record (fun s => (s,f s)) (measurable_id.prodMk hf) (H.bare ∘ Prod.fst)
    (H.measurable.comp measurable_fst) rfl

variable {C : Type} [Fintype C] [DecidableEq C] (len : C → ℕ)
variable (A G X : Type) [Fintype A] [DecidableEq A] [Fintype G] [Fintype X]
    [MeasurableSpace G] [MeasurableSingletonClass G] [Nonempty G]

def repair (hl : ∀ c, 2 ≤ len c) : Law N (S × Repair len A G X) :=
  letI := auxiliary_probability len A G X hl
  H.draw (auxiliaryLaw len A G X)

#print axioms XuGap.Forward.Law
#print axioms XuGap.Forward.Law.start
#print axioms XuGap.Forward.Law.probability
#print axioms XuGap.Forward.Law.extend
#print axioms XuGap.Forward.Law.draw
#print axioms XuGap.Forward.Law.record
#print axioms XuGap.Forward.Law.remember
#print axioms XuGap.Forward.Law.repair

end XuGap.Forward.Law
