import ChargeLimit.GramSamples
import ChargeLimit.MeanPolynomial

/-! A countable set of scalar equations. For each insertion use
five fixed Gram partners. For the degree-three insertions these
evaluations involve moments only through order six. -/
noncomputable section
open MeasureTheory Paper Filter
namespace ChargeLimit.Physical.TestFamily
open Moment

variable (B : TestFamily)

abbrev Insertion := Σ n : ℕ, ↥(B.atRadius n) × Slot

instance : Countable B.Insertion := by
  haveI : ∀ n, Countable (↥(B.atRadius n)) := fun n => (B.small n).to_subtype
  unfold Insertion
  infer_instance

def insertOp (i : B.Insertion) (z y w t : ℂ) : Moment.Family :=
  Moment.operator i.1 i.2.1 z y w t i.2.2

lemma insert_form (i : B.Insertion) (z y w t : ℂ) :
    Form (degree i.2.2) (odd i.2.2) (B.insertOp i z y w t) :=
  operator_form _ (supported.compact (B.inside _ i.2.1.property)) _ _ _ _ _

abbrev Chosen := {i : B.Insertion // Selected i.2.2}
abbrev MomentEquation := B.Chosen × Fin 5

def partner (q : B.MomentEquation) : Moment.Family :=
  mate (sample_mem (B.insert_form q.1.val) q.2)

def observable (q : B.MomentEquation) (z y w t : ℂ) : Moment.Family :=
  B.partner q * B.insertOp q.1.val z y w t

theorem observable_degree (q : B.MomentEquation) (z y w t : ℂ) :
    B.observable q z y w t ∈ words (degree q.1.val.2.2 + degree q.1.val.2.2) :=
  Moment.mul (mate_mem (sample_mem (B.insert_form q.1.val) q.2)) (B.insert_form _ _ _ _ _).degree

theorem six (q : B.MomentEquation) (z y w t : ℂ) :
    B.observable q z y w t ∈ words 6 :=
  words_mono (Nat.add_le_add (degree_le _) (degree_le _)) (B.observable_degree q z y w t)

def momentError (M : Functional) (q : B.MomentEquation) (z y w t : ℂ) : ℂ :=
  M (B.observable q z y w t)

lemma moment_row (M : Functional) (q : B.MomentEquation) :
    Monomials.Row (B.momentError M q) :=
  operator_row (M.comp (LinearMap.mulLeft ℂ (B.partner q)))
    q.1.val.1 q.1.val.2.1 q.1.val.2.2

def DeterminesMean (M : Functional) (s : Finset B.MomentEquation) : Prop :=
  ∀ z y w t, (∀ q ∈ s, B.momentError M q z y w t = 0) ↔
    ∀ q, B.momentError M q z y w t = 0

abbrev MomentBatch := {s : Finset B.MomentEquation // s.card ≤ 6}

instance : Countable B.MomentBatch := by
  unfold MomentBatch MomentEquation Chosen
  infer_instance

theorem determining_mean (M : Functional) : ∃ s : B.MomentBatch, B.DeterminesMean M s.val := by
  obtain ⟨s,hs,h⟩ := Monomials.six (B.moment_row M)
  exact ⟨⟨s,hs⟩,h⟩

variable {S : Type} [MeasurableSpace S] {P : Measure S} {T : S → QuantumTheory}
    {M : Functional}

theorem mean_chosen (h : Moment.Represents P T 6 M) (hw : ∀ᵐ s ∂P, IsWightman (T s))
    (z y w t : ℂ) : (∀ q, B.momentError M q z y w t = 0) ↔
      ∀ᵐ s ∂P, ∀ i : B.Chosen, B.insertOp i.val z y w t (T s) = 0 := by
  constructor
  · intro he
    apply ae_all_iff.mpr
    intro i
    exact h.five hw (B.insert_form i.val) (Nat.add_le_add (degree_le _) (degree_le _))
      (fun L => operator_row L i.val.1 i.val.2.1 i.val.2.2)
      z y w t (fun j => he (i,j))
  · intro he q
    apply h.of_zero (B.six q z y w t)
    filter_upwards [he] with s hs
    rw [observable,Pi.mul_apply,hs q.1,mul_zero]

theorem all_operators {R : QuantumTheory} (W : IsWightman R) (z y w t : ℂ) :
    (∀ i, B.insertOp i z y w t R = 0) ↔ ∀ q, B.errorAt (kin W) q z y w t = 0 := by
  constructor
  · intro h q
    unfold errorAt
    have he := h ⟨q.1.1,q.1.2.1,q.2⟩
    unfold insertOp at he
    rw [operator_value W _ _ _ (supported.compact (B.inside _ q.1.2.1.property)),he]
    simp [element]
  · intro h i
    exact B.detect_slot (z:=z) (y:=y) (w:=w) (t:=t) W i.1 i.2.1 i.2.2
      (fun b _ => h (⟨i.1,i.2.1,b,[]⟩,i.2.2))

theorem chosen_iff {R : QuantumTheory} (W : IsWightman R) (z y w t : ℂ)
    (ht : Cells.trace (kin W) z y = 0) :
    (∀ i : B.Chosen, B.insertOp i.val z y w t R = 0) ↔
      ∀ i, B.insertOp i z y w t R = 0 := by
  refine ⟨fun h => ?_,fun h i => h i.val⟩
  apply (B.all_operators W z y w t).mpr
  apply (B.short_equations W z y w t ht).mp
  rintro ⟨p,s⟩ hs
  exact B.error_of_slot W p s (h ⟨⟨p.1,p.2.1,s⟩,hs.1⟩)

end ChargeLimit.Physical.TestFamily
