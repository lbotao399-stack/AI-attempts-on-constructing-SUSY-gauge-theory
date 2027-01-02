import YM.RG.Block
set_option autoImplicit false
noncomputable section
namespace YM.RG.Patch
open Finset
open scoped Matrix.Norms.Frobenius BigOperators
variable (P : Patch) {G : Gauge}
def chordDist (_P : Patch) (u v : G.El) : ℝ := G.chord (u*v⁻¹)
lemma chordDist_nonneg (u v : G.El) : 0≤chordDist P u v := G.chord_nonneg _
lemma chordDist_symm (u v : G.El) : chordDist P u v=chordDist P v u := by
  unfold chordDist
  rw [←G.chord_inv (u*v⁻¹)]
  simp
lemma chordDist_triangle (u v w : G.El) : chordDist P u w≤chordDist P u v+chordDist P v w := by
  unfold chordDist
  have h : u*w⁻¹=(u*v⁻¹)*(v*w⁻¹) := by group
  rw [h]
  exact G.chord_triangle _ _

/-- Actual minimizing predictor of the native weighted squared-chord
cost. No lower bound on any individual (convolution) weight. -/
lemma best_chord_bound (Y : P.Connector G) (Q : G.El) {D : ℝ} (hD : 0≤D)
    (hy : ∀ x,P.chordDist (Y x) Q≤D) : P.chordDist (P.best Y) Q≤2*D := by
  have hmin := (P.bond_min Y).choose_spec Q
  have hprice (x : P.Points) (v : G.El) : G.price (Y x*v⁻¹)=P.chordDist (Y x) v^2/2 := by
    unfold chordDist
    rw [G.chord_price]
    ring
  unfold bondCost at hmin
  simp_rw [hprice] at hmin
  have hweighted : (∑ x,P.weight x*(P.chordDist (Y x) (P.best Y))^2) ≤ D^2 := by
    calc
      _ ≤ ∑ x,P.weight x*(P.chordDist (Y x) Q)^2 := by
        simp only [mul_div_assoc,Finset.sum_div] at hmin
        linarith
      _ ≤ ∑ x,P.weight x*D^2 := by
        apply sum_le_sum;intro x _
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (P.chordDist_nonneg _ _) (hy x) 2) (P.weight_nonneg x)
      _ = _ := by rw [←sum_mul,P.weight_sum,one_mul]
  have he (x : P.Points) : (P.chordDist (P.best Y) Q)^2 ≤ 2*(P.chordDist (Y x) (P.best Y))^2+2*D^2 := by
    have hx := P.chordDist_triangle (P.best Y) (Y x) Q
    rw [P.chordDist_symm (P.best Y) (Y x)] at hx
    have ha := P.chordDist_nonneg (Y x) (P.best Y)
    have hb := P.chordDist_nonneg (P.best Y) Q
    have hle := hx.trans (add_le_add_left (hy x) _)
    have hs := pow_le_pow_left₀ hb hle 2
    nlinarith [sq_nonneg (P.chordDist (Y x) (P.best Y)-D)]
  have hh : (P.chordDist (P.best Y) Q)^2≤4*D^2 := by
    calc
      _ = ∑ x,P.weight x*(P.chordDist (P.best Y) Q)^2 := by rw [←sum_mul,P.weight_sum,one_mul]
      _ ≤ ∑ x,P.weight x*(2*(P.chordDist (Y x) (P.best Y))^2+2*D^2) := by
        apply sum_le_sum;intro x _;exact mul_le_mul_of_nonneg_left (he x) (P.weight_nonneg x)
      _ = 2*(∑ x,P.weight x*(P.chordDist (Y x) (P.best Y))^2)+2*D^2 := by
        simp only [mul_add,Finset.sum_add_distrib]
        rw [←sum_mul,P.weight_sum,one_mul,Finset.mul_sum]
        congr 1;apply sum_congr rfl;intro x _;ring
      _ ≤ _ := by linarith
  nlinarith [P.chordDist_nonneg (P.best Y) Q]

/-- Both ACTUAL predictor branches satisfy the same deterministic
small-connector bound, including fallback tags. -/
theorem predictor_chord_bound (C : KernelChoices) (Y : P.Connector G) (Q : G.El)
    (r : P.Points) {D : ℝ} (hD : 0≤D) (hy : ∀ x,P.chordDist (Y x) Q≤D) :
    P.chordDist (P.predict C Y r) Q≤2*D := by
  unfold predict
  split_ifs
  · exact best_chord_bound P Y Q hD hy
  · exact (hy r).trans (by linarith)

end YM.RG.Patch
