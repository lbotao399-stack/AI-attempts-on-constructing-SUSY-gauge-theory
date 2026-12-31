import ChargeLimit.AnchorGrowth

/-! Only orders two, three and four enter calibration, including for indefinite trial data. Order six is reserved for the further clause. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Stability
open Physical GNS Ordered OneField
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {u x : Fit}

variable {B : TestFamily} {m m' : Word → ℂ}

def Short (m m' : Word → ℂ) :=
  ∀ b : Word, 2 ≤ b.length → b.length ≤ 4 → m b = m' b

lemma Short.pair (h : Short m m') (a b : Word)
    (ha : 2 ≤ a.length + b.length) (hb : a.length + b.length ≤ 4) :
    entry m a b = entry m' a b := by
  induction a generalizing b with
  | nil =>
    exact h b (by simpa only [List.length_nil,zero_add] using ha)
      (by simpa only [List.length_nil,zero_add] using hb)
  | cons e a ih =>
    rcases e with ⟨d,f⟩
    rw [entry,entry]
    refine Finset.sum_congr rfl fun j _ => congrArg _ (ih _ ?_ ?_) <;>
      simp only [List.length_cons] at * <;> omega

lemma Short.gram (h : Short m m') (a b : Formal)
    (ha : ∀ w ∈ a.support, w.length = 1 ∨ w.length = 2)
    (hb : ∀ w ∈ b.support, w.length = 1 ∨ w.length = 2) :
    GNS.gram (entry m) a b = GNS.gram (entry m') a b := by
  refine Finsupp.sum_congr fun v hv => Finsupp.sum_congr fun w hw => ?_
  specialize ha v hv
  specialize hb w hw
  exact congrArg _ (h.pair v w (by omega) (by omega))

namespace Port
variable (p : Port B)

lemma flux_short (z y : ℂ) (b : Word) (hb : b ∈ (p.flux z y).support) :
    b.length = 1 ∨ b.length = 2 := .inl (Screen.length (p.flux_grade z y) hb)

lemma transformed_short (x : Fit) (b : Word) (hb : b ∈ (transformed p x).support) :
    b.length = 1 ∨ b.length = 2 := by
  have ht := (Screen.left (x 0) (x 1) p.a.2.2 (innerIndex p.a.1)).bracket
    (Screen.raises_prepend (.bilinear true) p.a.2.1) 1
  exact (Screen.lengths ht.empty (Screen.response (x 2) p.a.2.2 true p.a.2.1).empty b hb).symm

theorem probes (h : Short m m') (i : Fin 3) (x : Fit) :
    atFit m (p.probe i) x = atFit m' (p.probe i) x := by
  fin_cases i
  · change (GNS.square m (p.flux (x 0) (x 1)):ℂ) = (GNS.square m' (p.flux (x 0) (x 1)):ℂ)
    rw [GNS.square,GNS.square,h.gram _ _ (p.flux_short (x 0) (x 1)) (p.flux_short (x 0) (x 1))]
  · change (GNS.square m (transformed p x):ℂ) = (GNS.square m' (transformed p x):ℂ)
    rw [GNS.square,GNS.square,h.gram _ _ (p.transformed_short x) (p.transformed_short x)]
  have h₄ : ∀ b : Word, b.length = 4 → m b = m' b := fun b hb => h b (by omega) hb.le
  have h₂ : Match m m' := fun b hb => h b (by omega) (by omega)
  change comparison m p.both (x 0) (x 1) (x 2) 1 = comparison m' p.both (x 0) (x 1) (x 2) 1
  simp only [comparison,both,h₂.vector]
  have hL := grade_left (x 0) (x 1) p.a.2.2 p.a.1 (.bilinear true) p.a.2.1
  have hR := grade_right (x 0) (x 1) p.a.2.2 p.a.1 (.bilinear true) p.a.2.1
  rw [fourth h₄ hL hL,fourth h₄ hR hR]

lemma slope_short (h : Short m m') : p.slope m = p.slope m' := by
  rw [slope,slope,h.gram _ _ (p.flux_short 0 1) (p.flux_short 1 0),
    h.gram _ _ (p.flux_short 0 1) (p.flux_short 0 1)]

theorem short_signal (h : Short m m') : p.Signal m ↔ p.Signal m' := by
  simp only [Signal,Visible,basis,p.slope_short h,p.probes h]

end Port

end ChargeLimit.Stability
