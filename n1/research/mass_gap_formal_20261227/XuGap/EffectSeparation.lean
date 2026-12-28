import XuGap.EffectMeasure

/-!
# Uniform vacuum separation with only the spectral and local field inputs
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {V : H →L[ℂ] H} {Ω : H} {Y : ℕ → H →L[ℂ] H} {m : ℕ} {C : ℝ}

def LiftCuts.full (p : LiftCuts V Ω) (Y : ℕ → H →L[ℂ] H) (f : TimeTest) :=
  ∑' j, ∫ t, f t • p.block Y j t

theorem LiftCuts.full_eq (p : LiftCuts V Ω) (h : LiftGrowth V Y m C) (f : TimeTest) :
    p.full Y f = p.column h f := by
  unfold full column LowerTransfer.translate
  exact tsum_congr fun j => (p.term h f j).symm

theorem LiftCuts.dagger_eq (p : LiftCuts V Ω) (h : LiftGrowth V Y m C)
    {r : ℝ} {f : TimeTest} (hf : shortSupport r f) :
    p.full (fun j => star (Y j)) hf.dagger Ω = p.daggerVacuum h hf := by
  rw [p.full_eq (h.starred p.hermitian)]
  rfl

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ι : Type*} {l : Filter ι} {V : ι → H →L[ℂ] H} {Ω : H} {Y : ι → ℕ → H →L[ℂ] H}
  {m : ℕ} {C : ℝ} (p : ∀ i, LiftCuts (V i) Ω) (h : ∀ i, LiftGrowth (V i) (Y i) m C)

def ShrinkingLocal (l : Filter ι) (R : ℝ) (p : ∀ i, LiftCuts (V i) Ω)
    (Y : ι → ℕ → H →L[ℂ] H) : Prop :=
  ∀ (b : ContDiffBump (0:ℝ)), 4*1*b.rOut ≤ 1 →
    ∀ (r : ℝ), 0 < r → 2*r ≤ 1 →
    ∀ (f : TimeTest) (hf : shortSupport r f), ∀ᶠ i in l,
      ObservedColumn R b r (V i) Ω ((p i).full (Y i) f)
        ((p i).full (fun j => star (Y i j)) hf.dagger Ω)

include h in
theorem uniform_graph_separation {R : ℝ} (hc : 0 ≤ C)
    (hv : ∀ j, Tendsto (fun i => ‖star (Y i j) Ω‖) l (𝓝 0))
    (hs : ShrinkingLocal l R p Y) : Tendsto (fun i => Y i 0) l (𝓝 0) := by
  obtain ⟨b,K,hb,hk,hu⟩ := observed_bound H R
  obtain ⟨B,_,ha⟩ := short_compression p h hc hv
  apply Metric.tendsto_nhds.mpr
  intro δ hd
  obtain ⟨t,r,ht,hr,hr',he⟩ := choose_separation (C := K) (B := B) hd
  obtain ⟨f,hf,hc',hn,hz⟩ := ha r t hr ht
  filter_upwards [hs b hb r hr hr' f hf, lift_limit hz he] with i hi hg
  rw [(p i).full_eq (h i),(p i).dagger_eq (h i) hf] at hi
  have ha' := hu hr' hr.le ht (p i).hermitian (p i).contract_low (p i).idem hi
  simp only [dist_zero_right]
  refine lt_of_le_of_lt ((hc' i).trans ?_) hg
  exact mul_le_mul_of_nonneg_left (add_le_add_left
    (ha'.trans (add_le_add_left (mul_le_mul_of_nonneg_left (hn i) (by positivity)) _)) _)
    (by norm_num)

end

#print axioms XuGap.LiftCuts.full_eq
#print axioms XuGap.LiftCuts.dagger_eq
#print axioms XuGap.uniform_graph_separation

end XuGap
