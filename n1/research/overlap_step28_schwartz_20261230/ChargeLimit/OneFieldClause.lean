import ChargeLimit.OneFieldMixedRow
import ChargeLimit.OneFieldClock
import ChargeLimit.OneFieldSystem

/-! The clock, vacuum residuals and one-letter Gram comparisons together form one countable list. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.OneField
open Physical GNS Spectrum Ordered
variable {T : QuantumTheory} {W : SectorBase T} {m : Word → ℂ}
variable {B : TestFamily} {z y w : ℂ}

open Monomials

abbrev Clause (B : TestFamily) := Option (B.Insertion ⊕ EnergyIndex B)

instance (B : TestFamily) : Countable (EnergyIndex B) := by
  haveI : ∀ n, Countable (↥(B.atRadius n)) := fun n => (B.small n).to_subtype
  unfold EnergyIndex
  infer_instance

def read (m : Word → ℂ) (z y w : ℂ) : Clause B → ℂ
  | none => clockRow m z y w 1
  | some (.inl i) => Ward.error B m z y w i []
  | some (.inr q) => comparison m q z y w 1

theorem all_iff : (w ≠ 0 ∧ ∀ c : Clause B, read m z y w c = 0) ↔ Algebra B m z y w := by
  constructor
  · rintro ⟨hw,h⟩
    exact ⟨(compare_iff (w:=w)).mp fun q => h (some (.inr q)),hw,
      (clock_zero (w:=w)).mp (h none),fun i => Complex.ofReal_eq_zero.mp (h (some (.inl i)))⟩
  rintro ⟨ha,hw,hc,he⟩
  refine ⟨hw,?_⟩
  rintro (_|i|q)
  · exact (clock_zero (w:=w)).mpr hc
  · exact Complex.ofReal_eq_zero.mpr (he i)
  · exact (compare_iff (w:=w)).mpr ha q

theorem read_congr {m' : Word → ℂ} (h : Screen.Coincide m m') (c : Clause B)
    (z y w : ℂ) : read m z y w c = read m' z y w c := by
  rcases c with _|i|⟨n,f,d,i,j⟩
  · simp only [read,clockRow,Screen.same_clock h]
  · exact congrArg Complex.ofReal (Screen.same_error h z y w i.1 i.2.1 i.2.2)
  have h₂ : Match m m' := fun b hb => h b (.inl hb)
  have h₄ : ∀ b : Word, b.length = 4 → m b = m' b := fun b hb => h b (.inr (.inr (.inl hb)))
  dsimp only [read,comparison]
  rw [fourth h₄ (grade_right z y i n d f) (grade_right z y j n d f),
    fourth h₄ (grade_left z y j n d f) (grade_left z y i n d f)]
  simp only [h₂.vector]

def formula (V : Kinematics T) (q : Clause B × T.domain) : Formula :=
  match q.1 with
  | none => clockRow (vacuumNumber V)
  | some (.inl i) => fun z y w t => residual q.2 (vacuum V) i.1 i.2.1 z y w t i.2.2
  | some (.inr i) => comparison (vacuumNumber V) i

theorem shape (V : Kinematics T) (q : Clause B × T.domain) : Row (formula V q) := by
  rcases q with ⟨(_|i|i),u⟩
  · exact clock_shape V
  · exact residual_row _ _ _ _ _
  · exact comparison_row V i

end ChargeLimit.OneField
