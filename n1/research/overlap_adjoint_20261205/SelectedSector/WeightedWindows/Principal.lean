import WeightedWindows.Shift

/-! Estimate every principal resolvent from the ambient data. The only auxiliary weight is on each successive edge of the centered resolvent identity. -/
namespace XuGap.WeightedWindows
noncomputable section
open scoped BigOperators

open WindowJets WickJets Matrix
open ColumnWeights (Endpoints Precision)
open scoped ContDiff
open Filter Topology

variable {G I : Type} {τ : G → ℝ} {Z A R L : Matrix G G ℝ}
    {K N : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E} {t D B P Q : ℝ} {f g : E → ℝ}

open ActualPrincipalGramSpectral851 ActualPrincipalPathPower851
open ActualResolventExponential851 ActualPhysicalWindowResidual851 ActualSelectedCovarianceDerived851
open ActualPhysicalWindowDecay851 ActualRowColQuadratic851
variable [Fintype G] [Fintype I] [DecidableEq G] [DecidableEq I]
    {U : E → Matrix G G ℝ} {j : E → G → ℝ} {d : G → G → ℝ}
    {ρ σ β μ M T v r C : ℝ}
    (h : Precision N u t D τ d ρ μ M P T U j L)
    (pos : ∀ w, (U w).PosDef)
    (s : Travel N τ Z) (hv : 0 ≤ v)

include h pos s hv in
theorem principal (e : I ↪ G) (i a : I) :
    marked N u (factor M v*t) (N*D*τ (e i))
      (factor M v * price N d ρ μ M P Z L (e i) (e a))
      (fun w => (shifted U e v w)⁻¹ i a) := by
  have hM := h.floor.trans h.high
  have fp := factor_pos hM hv
  have pp (w : E) : (shifted U e v w).PosDef :=
    shifted_positive e hv (pos w)
  have ht := mul_nonneg fp.le h.pos.le
  have lt := (mul_le_of_le_one_left h.pos.le (factor_le hM hv)).trans h.small
  have p := inverse e (fun w => factor M v • shifted U e v w) s ht lt h.rate
    (fun b c => add_nonneg (h.price.nn b c) (diag_nn hM b c)) (kernel_nn (spectral_data h))
    (fun w => (pp w).smul fp) (matrix h hv e)
    (scaled (spectral_data h) h.lower h.upper (weighted h) e hv) le_rfl i a
  have q := p.scale ht fp.le
  have eq (w : E) : factor M v * (factor M v • shifted U e v w)⁻¹ i a =
      (shifted U e v w)⁻¹ i a :=
    congrArg (fun Y : Matrix I I ℝ => Y i a) (undo hM hv _ (pp w))
  simp only [eq] at q
  exact q

variable (O : NativeWindowRoster G)

include h pos s hv in
theorem column (i a : G) :
    marked N u (factor M v*t) (N*D*τ a)
      (factor M v * price N d ρ μ M P Z L a i)
      (fun w => actualRtilde (U w) O v a i) := by
  by_cases e : a ∈ O.patch i
  · simp only [actualRtilde,dif_pos e,shift_window]
    exact principal h pos s hv (O.embed i) ⟨a,e⟩ (O.index i)
  have fp := (factor_pos (h.floor.trans h.high) hv).le
  simp only [actualRtilde,dif_neg e]
  exact fixed 0 (by rw [norm_zero]; exact mul_nonneg fp (price_nn h s a i))
    (mul_nonneg fp h.pos.le)
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) h.rate) (s.nn _))

include h pos s in
theorem unshifted (O : NativeWindowRoster G) (i a : G) :
    marked N u t (N*D*τ a) (price N d ρ μ M P Z L a i)
      (fun w => actualRtilde (U w) O 0 a i) := by
  have e : factor M 0 = 1 := by rw [factor,add_zero,div_self (h.floor.trans h.high).ne']
  simpa only [e,one_mul] using column h pos s le_rfl O i a

end
end XuGap.WeightedWindows
#print axioms XuGap.WeightedWindows.principal
#print axioms XuGap.WeightedWindows.column
#print axioms XuGap.WeightedWindows.unshifted
