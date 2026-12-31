import ChargeLimit.BornValues
import ChargeLimit.BornAgree

/-! Transfer of the two- and three-point identities through an
ordinary mean. This positivity argument is about Hilbert norms in
the continuum sectors. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Born
open Ordered Physical FromTarget
variable {R : QuantumTheory} {f : Test} {α : Fin 2} {n : ℕ}
variable {z y w u v t : ℂ}
open Physical.Moment
variable {A B : Moment.Family} {m : ℕ} {M N : Moment.Functional}
variable {D E : Data} {L K : Regulators}
variable {S : Type} [MeasurableSpace S] {P : Measure S} {U : S → QuantumTheory}

def Valid (R : QuantumTheory) (z y w : ℂ) :=
  (IsWightman R ∧ ∃ a : Supersymmetry R, a.z = z ∧ a.y = y ∧ a.w = w) ∧ Interacting R

lemma norm_ae_zero (ha : Moment.Represents P U 3 M)
    (hw : ∀ s, IsWightman (U s)) {hf : HasCompactSupport (⇑f)}
    (he : M (normWord α hf) = 0) :
    ∀ᵐ s ∂P, response (kin (hw s)) α f = 0 := by
  have eq (s : S) : (Moment.value (U s) (normWord α hf)).re =
      ‖(response (kin (hw s)) α f:(U s).H)‖^2 := by
    rw [norm_value (base (hw s)),← Complex.ofReal_pow,Complex.ofReal_re]
  have hl := words_mono (by decide : 2 ≤ 3) (ho_le _ (norm_length α hf))
  have hu := ha.positive_zero hl (by rw [he]; rfl)
    (Eventually.of_forall fun s => (eq s).symm ▸ sq_nonneg _)
  filter_upwards [hu] with s hs
  rw [eq s] at hs
  exact Subtype.ext (norm_eq_zero.mp (sq_eq_zero_iff.mp hs))

theorem mean_response [IsProbabilityMeasure P] (ha : Moment.Represents P U 3 M)
    (hc : ∀ s, Valid (U s) z y w) :
    ∃ (α : Fin 2) (n : ℕ) (f : Test) (hf : f ∈ supported n),
      M (normWord α (supported.compact hf)) ≠ 0 := by
  obtain ⟨B⟩ := test_family_exists
  let W := fun s => (hc s).1.1
  haveI : ∀ n, Countable (↥(B.atRadius n)) := fun n => (B.small n).to_subtype
  by_contra! h
  have hh : ∀ᵐ s ∂P, ∀ (α : Fin 2) (n : ℕ) (f : ↥(B.atRadius n)),
      response (kin (W s)) α f = 0 :=
    ae_all_iff.mpr fun α => ae_all_iff.mpr fun n => ae_all_iff.mpr fun f =>
      norm_ae_zero ha W (h α n f (B.inside n f.property))
  obtain ⟨s,hs⟩ := hh.exists
  obtain ⟨a,_⟩ := (hc s).1.2
  obtain ⟨α,n,f,hf⟩ := response_countable (W s) (connected_of_interacting _ (hc s).2) a B
  exact hf (hs α n f)

end ChargeLimit.Born
