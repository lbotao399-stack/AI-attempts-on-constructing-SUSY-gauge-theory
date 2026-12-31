import ChargeLimit.Accretive

/-! A bounded family commuting with itself and its adjoints. Work
in its bicommutant so that the construction needs no separability
assumption on the Hilbert space or countability of the family. -/
noncomputable section
open WeakDual
open scoped InnerProductSpace
namespace ChargeLimit.Spectral
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

structure Joint (ι H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  op : ι → H →L[ℂ] H
  commutes : ∀ i j, Commute (op i) (op j)
  adjoints : ∀ i j, Commute (star (op i)) (op j)

namespace Joint
variable {ι : Type} (R : Joint ι H)

def commutant := StarSubalgebra.centralizer ℂ (Set.range R.op)
def algebra := StarSubalgebra.centralizer ℂ (R.commutant : Set (H →L[ℂ] H))

lemma in_commutant (i : ι) : R.op i ∈ R.commutant := by
  rw [commutant,StarSubalgebra.mem_centralizer_iff]
  rintro _ ⟨j,rfl⟩
  exact ⟨R.commutes j i,R.adjoints j i⟩

lemma mem_algebra {a : H →L[ℂ] H} :
    a ∈ R.algebra ↔ ∀ b ∈ R.commutant, b * a = a * b := by
  rw [algebra,StarSubalgebra.mem_centralizer_iff]
  exact ⟨fun h b hb => (h b hb).1,fun h b hb => ⟨h b hb,h _ (star_mem hb)⟩⟩

lemma op_mem (i : ι) : R.op i ∈ R.algebra := by
  apply R.mem_algebra.mpr
  intro b hb
  rw [commutant,StarSubalgebra.mem_centralizer_iff] at hb
  exact (hb _ ⟨i,rfl⟩).1.symm

lemma subset_commutant : R.algebra ≤ R.commutant := by
  intro a ha
  rw [commutant,StarSubalgebra.mem_centralizer_iff]
  rintro _ ⟨i,rfl⟩
  exact ⟨R.mem_algebra.mp ha _ (R.in_commutant i),
    R.mem_algebra.mp ha _ (star_mem (R.in_commutant i))⟩

instance : IsClosed (R.algebra : Set (H →L[ℂ] H)) := by
  rw [algebra,StarSubalgebra.coe_centralizer]
  exact Set.isClosed_centralizer _

instance : CommCStarAlgebra R.algebra where
  mul_comm a b := Subtype.ext (R.mem_algebra.mp b.property _ (R.subset_commutant a.property))

def element (i : ι) : R.algebra := ⟨R.op i,R.op_mem i⟩

abbrev Point := characterSpace ℂ R.algebra

lemma contractive (φ : R.Point) (b : R.algebra) : ‖φ b‖ ≤ ‖b‖ :=
  NonUnitalStarAlgHom.norm_apply_le φ b

lemma nonneg (φ : R.Point) (b : R.algebra) (h : ∀ v, 0 ≤ (⟪v,b.val v⟫_ℂ).re) :
    0 ≤ (φ b).re := by
  by_contra! hn
  have ht : 0 < -(φ b).re := neg_pos.mpr hn
  let c := (‖b.val‖^2 + 1) / (-(φ b).re * 2)
  have hc : 0 ≤ c := by unfold c; positivity
  have he : c * (-(φ b).re * 2) = ‖b.val‖^2 + 1 := div_mul_cancel₀ _ (by positivity)
  have ha := (R.contractive φ ((c:ℂ) • 1 - b)).trans (bound b.val h hc)
  rw [map_sub,map_smul,map_one,smul_eq_mul,mul_one] at ha
  have hk := pow_le_pow_left₀ (norm_nonneg _) ha 2
  rw [Real.sq_sqrt (by positivity),Complex.sq_norm,Complex.normSq_apply] at hk
  simp only [Complex.sub_re,Complex.ofReal_re,Complex.sub_im,Complex.ofReal_im] at hk
  nlinarith [sq_nonneg (φ b).re,sq_nonneg (φ b).im]

end Joint
end ChargeLimit.Spectral
