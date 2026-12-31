import KernelJets.Away

/-! A partial exterior sum over any fixed branch selection. Its integral bound uses the same common Gaussian integral for every word. -/
namespace XuGap.KernelJets
noncomputable section
open scoped BigOperators

open WickJets Matrix
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} {u : E} {D B : ℝ}
open Filter Topology MeasureTheory MagneticGrid
open scoped ENNReal
variable {ι : Type} [Fintype ι] {chart : Set (ι → ℝ)}
open Guarded InteriorJets GroupedPaths
variable {T J χ Seed Out : Type} [Fintype χ] [Fintype Out]
    (coord : J × χ ↪ ι) (blocked : Seed → Finset T) {n : ℕ} (g : Fin n → Record T J)
    {R d₁ L H G P : ℝ} (pr : 0 < R) (lo : 1 < d₁) (hi : d₁ < 2)
    (hl : 0 ≤ L) (hh : 1 ≤ H) (loss : controls χ K d₁ H) (hg : 0 ≤ G) (hp : 0 ≤ P)
    {target : Out → chart → ℂ} (ext : Extension K u R L G P target)
    {W : chart → ℝ} {F : chart → E → ℂ} (q : Variation K u D W F)
variable {γ : Type} [Fintype γ] [DecidableEq ι]
    (old : Finset J) {β : ℂ} {Kc Dc a : ℝ} {Q C : Matrix ι ι ℝ}
    {d : γ → ι → ℝ} {x : γ → ℝ} {ρ : γ → (ι → ℝ) → ℂ}
    (data : GaussianData Q C β Kc Dc a R 1 0 (embed coord old) d x ρ (fun _ => 1) chart)
    (dom : MeasurableSet chart)
    {m : ℕ} (hm : m ≤ K) (v : Fin m → E) (hv : ∀ i, ‖v i‖ ≤ 1)
variable {A b₀ : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ b₀) {w : E}
    (valid : ext.valid w)
    (cap : ∀ z, priced K w (A*energy z.val)
      (b₀ * (∏ i, ratioPrice d x i z.val) * Real.exp (1/(16*Kc)*energy z.val)) (F z))

include pr lo hi hl hh loss hg hp q data hm hv ha hb valid cap dom in
theorem single_integrable (p : picks g) (y : Out) :
    Integrable (reading Q β (branch coord blocked g ext F d₁ p y) w v) := by
  have h := common coord blocked g pr lo hi hl hh loss hg hp ext q p y
  exact ((major_integrable data K).mul_const (b₀ * ((4*(H*L)*(∑ i, ((g i).guards.length:ℝ))+(A+G))^m * P))).mono'
    (measured_reading h dom Q β w hm v).aestronglyMeasurable
    (Eventually.of_forall (single_away coord blocked g pr lo hi hl hh loss hg hp ext q old data hm v hv ha hb valid cap p y))

include pr lo hi hl hh loss hg hp q data hm hv ha hb valid cap dom in
theorem partial_price (U : Finset (picks g)) (y : Out) :
    ‖∑ p ∈ U, ∫ z, reading Q β (branch coord blocked g ext F d₁ p y) w v z‖ ≤
      ((∫ z, major Q β Kc d x K z) * b₀) * ((4*(H*L)*(∑ i, ((g i).guards.length:ℝ))+(A+G))^m * P) := by
  let h := fun p y => reading Q β (branch coord blocked g ext F d₁ p y) w v
  have ok (p) (_ : p ∈ U) : Integrable (h p y) :=
    single_integrable coord blocked g pr lo hi hl hh loss hg hp ext q old data dom hm v hv ha hb valid cap p y
  rw [← integral_finsetSum _ ok,mul_assoc,← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans (integral_mono
    (integrable_finsetSum _ ok).norm ((major_integrable data K).mul_const _) ?_)
  intro z
  refine (norm_sum_le _ _).trans (le_trans ?_
    (away coord blocked g pr lo hi hl hh loss hg hp ext q old data hm v hv ha hb valid cap z))
  exact (Finset.sum_le_sum (s := U) fun p _ =>
      Finset.single_le_sum (f := fun j => ‖h p j z‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ y)).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U)
      (fun _ _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _))

end
end XuGap.KernelJets
#print axioms XuGap.KernelJets.single_integrable
#print axioms XuGap.KernelJets.partial_price
