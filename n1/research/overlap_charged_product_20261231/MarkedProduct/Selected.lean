import MarkedProduct.PrefixLimits
import MarkedProduct.Product

/-! The short-distance identity may be proved only after the two physical limits. Its normalized scalar is still a test of the original ordered determinant. -/

noncomputable section

open Filter Topology Set Function
open MeasureTheory
open LatticeDag LatticeDag.Flow
open scoped SchwartzMap
open GoT GoT.Theory LatticeGap LatticeDag.BoundsSplit LatticeDag.NameList
open LatticeDag.FieldNodes LatticeDag.Decay LatticeDag.Charges
open SparseRunning ChargedWave

namespace MarkedProduct

variable {r : Rates} {a h b B : ℝ} {x : ℕ → ℂ}

def Selected (r : Rates) (a h : ℝ) (x : ℕ → ℂ) (b B : ℝ) : Prop :=
  ∀ᶠ m in atTop, ∃ u ∈ closure (PriceSet r (tier a h r.L m)),
    b ≤ ‖(u:ℂ)^2 * x m‖ ∧ ‖(u:ℂ)^2 * x m‖ ≤ B

theorem vanishes (p : 0 < h) (v : Selected r a h x b B) :
    Tendsto x atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε e
  obtain ⟨D,c,g⟩ := threshold e B
  filter_upwards [v,(diverges r a p).eventually (eventually_ge_atTop D)] with m s t
  obtain ⟨u,f,_,w⟩ := s
  have d := t.trans (closed_price f).1
  have w' := w.trans_lt (g _ d)
  rw [norm_mul, norm_pow,Complex.norm_real,Real.norm_eq_abs,mul_comm ε] at w'
  rw [dist_zero_right]
  exact lt_of_mul_lt_mul_left w' (sq_nonneg _)

theorem survives (p : 0 < h) (e : 0 < b) (v : Selected r a h x b B) :
    ¬ Small x := by
  rintro ⟨C,ρ,y,z,w⟩
  obtain ⟨K,k,_,d⟩ := polynomial r a p
  obtain ⟨m,⟨u,f,j,_⟩,l,t⟩ := (v.and (d.and (beat y z (C/4) K k e))).exists
  have bnd := (closed_price f).2.trans l
  have s : b ≤ (K * len m ^ k)^2 * (C * ρ^m) := by
    rw [norm_mul,norm_pow, Complex.norm_real,Real.norm_eq_abs] at j
    exact j.trans (mul_le_mul (pow_le_pow_left₀ (abs_nonneg u) bnd 2) (w m)
      (norm_nonneg _) (sq_nonneg _))
  unfold len at s
  linarith only [s,t]

theorem test (p : 0 < h) (e : 0 < b) (v : Selected r a h x b B) (d : ℕ) :
    TraceTest d x :=
  ⟨blocks_of_limit (vanishes p v) d, survives p e v⟩

variable {P : Programme} {n : Names}

def SelectionTest (P : Programme) (n : Names) : Prop :=
  ∀ s, EnergyZero (P.limit s).T →
    ∃ f g : Test, TimeOrdered ![f,g] ∧ ∃ (r : Rates) (a h b B : ℝ), 0 < a ∧
      0 < h ∧ 0 < b ∧ Selected r a h (observe s.S (total n) (total n) f g h) b B

theorem pair_of_selected (t : SelectionTest P n) : Pair P n := by
  intro s e
  obtain ⟨f,g,o,r',a',h',b',B',_,p,u,v⟩ := t s e
  exact ⟨f,g,o,total n,total n,total_mem n,total_mem n,h',p,
    (raw_iff s 0 (total n) (total n) f g h' o _).mpr (test p u v _)⟩

end MarkedProduct

#print axioms MarkedProduct.vanishes
#print axioms MarkedProduct.survives
#print axioms MarkedProduct.test
#print axioms MarkedProduct.pair_of_selected
