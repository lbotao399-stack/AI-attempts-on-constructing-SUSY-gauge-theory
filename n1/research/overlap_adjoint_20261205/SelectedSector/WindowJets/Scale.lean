import WindowJets.Product

/-! Separate ordinary rescaling of the amplitude from a rescaling that improves only the positive derivative orders. -/
namespace XuGap.WindowJets
noncomputable section
open scoped BigOperators

open WickJets Matrix
open scoped ContDiff
open Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} {u : E} {t D B P Q : ℝ} {f g : E → ℝ}

theorem marked.of_active (h : ContDiff ℝ K f) (z : ‖f u‖ ≤ P) (lt : t ≤ 1) (hd : 0 ≤ D)
    (b : ∀ i, 1 ≤ i → i ≤ K → ‖iteratedFDeriv ℝ i f u‖ ≤ D^i * (t*P)) :
    marked K u t D P f := by
  refine ⟨⟨h,fun i hi => ?_⟩,b⟩
  by_cases e : i = 0
  · subst i
    simpa only [norm_iteratedFDeriv_zero,pow_zero,one_mul] using z
  exact (b i (by omega) hi).trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left ((norm_nonneg _).trans z) lt) (pow_nonneg hd _))

theorem marked.scale (p : marked K u t D P f) (ht : 0 ≤ t) {a : ℝ} (ha : 0 ≤ a) :
    marked K u t D (a*P) (fun w => a*f w) := by
  simpa only [zero_add] using (fixed a (by rw [Real.norm_eq_abs,abs_of_nonneg ha] :
    ‖a‖ ≤ a) ht le_rfl).mul p

theorem marked.damp (p : marked K u t D P f) (ht : 0 ≤ t) (lt : t ≤ 1) (hd : 0 ≤ D)
    {a : ℝ} (ha : 0 ≤ a) (l : a ≤ 1) :
    marked K u (a*t) D P (fun w => a*f w) := by
  have q := p.scale ht ha
  refine marked.of_active q.plain.1 ((cost q.plain).trans (mul_le_of_le_one_left p.nn l))
    ((mul_le_of_le_one_left ht l).trans lt) hd (fun i lo hi => ?_)
  exact (q.active i lo hi).trans_eq (by ring)

theorem marked.shift (p : marked K u t D P f) (ht : 0 ≤ t) (lt : t ≤ 1) (hd : 0 ≤ D)
    {a : ℝ} (ha : 0 ≤ a) (l : a ≤ 1) (b : ℝ) (hb : ‖a*b‖ ≤ Q) :
    marked K u (a*t) D (P+Q) (fun w => a*(f w+b)) := by
  simp only [mul_add]
  exact add (p.damp ht lt hd ha l) (fixed _ hb (mul_nonneg ha ht) hd)

end
end XuGap.WindowJets
#print axioms XuGap.WindowJets.marked.of_active
#print axioms XuGap.WindowJets.marked.scale
#print axioms XuGap.WindowJets.marked.damp
#print axioms XuGap.WindowJets.marked.shift
