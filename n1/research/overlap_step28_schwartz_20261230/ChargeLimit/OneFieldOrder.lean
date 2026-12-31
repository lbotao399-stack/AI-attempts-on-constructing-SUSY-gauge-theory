import ChargeLimit.OneFieldSamples
import ChargeLimit.ScreenGrade

/-! Even before taking a limit or imposing positivity, each number in the single-letter frequency tests is determined by the two-field list. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.OneField
open Physical GNS Spectrum
variable {T : QuantumTheory} {W : SectorBase T} {m : Word → ℂ}
variable {B : TestFamily} {z y w : ℂ}

variable {m' : Word → ℂ}

def Match (m m' : Word → ℂ) : Prop := ∀ b : Word, b.length = 2 → m b = m' b

lemma grade_one (d : Paper.Field) (f g : Test) (n : ℕ) :
    quadrature g (ket [(d,f)]) n ∈ Screen.grade 1 := by
  unfold quadrature
  refine Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ ?_
  rw [motion_shift]
  have h : (shiftWord a [(d,f)]).length = 1 := rfl
  exact h ▸ Screen.of_ket (shiftWord a [(d,f)])

lemma Match.entry (h : Match m m') (a b : Word) (ha : a.length + b.length = 2) :
    GNS.entry m a b = GNS.entry m' a b := by
  induction a generalizing b with
  | nil => exact h b (by simpa only [List.length_nil,zero_add] using ha)
  | cons d a ih =>
    rcases d with ⟨l,f⟩
    rw [GNS.entry,GNS.entry]
    refine Finset.sum_congr rfl fun j _ => congrArg _ (ih _ ?_)
    simpa only [List.length_cons,add_assoc,add_comm 1] using ha

theorem Match.term (h : Match m m') (d : Paper.Field) (f g : Test) (n : ℕ) :
    GNS.square m (quadrature g (ket [(d,f)]) n) =
      GNS.square m' (quadrature g (ket [(d,f)]) n) := by
  apply congrArg Complex.re
  refine Finsupp.sum_congr fun a ha => Finsupp.sum_congr fun b hb => ?_
  have hu := grade_one d f g n
  exact congrArg _ (h.entry a b (by rw [Screen.length hu ha,Screen.length hu hb]))

theorem Match.samples (h : Match m m') (B : TestFamily) : Samples B m ↔ Samples B m' := by
  unfold Samples zeroTest
  simp only [h.term]

end ChargeLimit.OneField
