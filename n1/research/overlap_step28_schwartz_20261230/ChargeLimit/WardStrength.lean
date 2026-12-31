import ChargeLimit.WardLinear

/-! The strength contact has a link derivative times two gluinos
and a scalar term. Both are retained with the article's signs. -/
noncomputable section
open Paper Matrix MeasureTheory
namespace ChargeLimit.LatticeWard
open ChargeLimit.Finite Contact
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ} {Z : MatrixZ} {k : ℕ}
variable {O A B : Observable N} {x : Fin k → Lattice N} {l : Fin k → Paper.Field}

lemma atom_deriv (p q : Component N) :
    Paper.deriv p (gluino q) = if p = q then 1 else 0 := by
  have h := deriv_gen p q (1 : Grassmann N)
  rw [one_mul,Paper.deriv_one,zero_mul,sub_zero] at h
  exact h

lemma strength_deriv (x : Lattice N) (ρ σ s r : Fin 4) (b : Fin 3)
    (U : GaugeField (N*2)) :
    Paper.deriv (x,r,b) (latticeField x U (.strength ρ σ s)) =
      if r = s then fieldStrength U x ρ σ b • (1 : Grassmann N) else 0 := by
  by_cases h : r = s <;>
    simp [latticeField,map_sum,atom_deriv,smul_ite,h]

lemma slope_times_generator {f : GaugeField (N*2) → ℂ} (h : Smooth f) (p : Component N)
    (e a) (U) :
    linkSlope e a (fun U => f U • gluino p) U = linkSlope e a f U • gluino p :=
  (h.smul (smooth_const (gluino p))).slope_eq
    ((h.slope e a U).map (LinearMap.toSpanSingleton ℂ (Grassmann N) (gluino p)))

lemma strength_slope (x : Lattice N) (ρ σ s : Fin 4) (e a) (U) :
    linkSlope e a (fun U => latticeField x U (.strength ρ σ s)) U =
      ∑ b, linkSlope e a (fun V => fieldStrength V x ρ σ b) U • gluino (x,s,b) := by
  simp only [latticeField]
  rw [slope_sum _ (F:=fun b V => fieldStrength V x ρ σ b • gluino (x,s,b))
    (fun b => (strength_smooth x ρ σ b).smul (smooth_const _))]
  exact Finset.sum_congr rfl fun b _ => slope_times_generator (strength_smooth x ρ σ b) _ _ _ _

theorem strength (β : ℝ) (x : Lattice N) (α ρ σ s : Fin 4) (U : GaugeField (N*2)) :
    variation β x α (fun U => latticeField x U (.strength ρ σ s)) U =
      (∑ μ, ∑ a, (∑ b, linkSlope (fineSite x,μ) a (fun V => fieldStrength V x ρ σ b) U •
        gluino (x,s,b)) * turnField x α μ a) +
      ∑ b, (gluinoShift β x α s b U * fieldStrength U x ρ σ b) • (1 : Grassmann N) := by
  simp only [variation,strength_slope,strength_deriv,smul_ite,smul_zero,smul_smul]
  congr 1
  rw [Finset.sum_eq_single_of_mem s (Finset.mem_univ s)]
  · simp
  intro i _ hi
  simp [hi]

end ChargeLimit.LatticeWard
