import Paper.Step24
import ChargeLimit.ContactSmooth

/-! Linearity and bounded measurability of the article's
right supervariation on smooth observables. -/
noncomputable section
open Paper Matrix MeasureTheory
namespace ChargeLimit.LatticeWard
open ChargeLimit.Finite Contact
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ} {Z : MatrixZ} {k : ℕ}

abbrev Observable (N : ℕ+) := GaugeField (N*2) → Grassmann N
variable {O : Observable N}

lemma slope_sum {ι : Type} (s : Finset ι) {F : ι → Observable N} (h : ∀ i, Smooth (F i))
    (e a) (U) : linkSlope e a (fun U => ∑ i ∈ s, F i U) U = ∑ i ∈ s, linkSlope e a (F i) U :=
  (Smooth.sum s h).slope_eq (Slope.sum s fun i => (h i).slope e a U)

lemma slope_scale (h : Smooth O) (z : ℂ) (e a) (U) :
    linkSlope e a (fun U => z • O U) U = z • linkSlope e a O U :=
  ((smooth_const z).smul h).slope_eq ((h.slope e a U).map (z • LinearMap.id))

theorem variation_sum {ι : Type} (s : Finset ι) {F : ι → Observable N} (h : ∀ i, Smooth (F i))
    (β : ℝ) (p : Lattice N) (α : Fin 4) (U) :
    variation β p α (fun U => ∑ i ∈ s, F i U) U = ∑ i ∈ s, variation β p α (F i) U := by
  simp only [variation,slope_sum s h,Finset.sum_mul,map_sum,Finset.smul_sum,Finset.sum_add_distrib]
  congr 1 <;> rw [Finset.sum_comm (s:=s)] <;>
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem variation_scale (h : Smooth O) (z : ℂ) (β : ℝ) (p : Lattice N) (α : Fin 4) (U) :
    variation β p α (fun U => z • O U) U = z • variation β p α O U := by
  simp only [variation,slope_scale h,smul_mul_assoc,map_smul,smul_add,Finset.smul_sum]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => smul_comm _ _ _)

theorem variation_tame (h : Smooth O) (β : ℝ) (p : Lattice N) (α : Fin 4) :
    Tame (variation β p α O) := by
  apply Tame.add
  · exact Tame.sum _ fun μ => Tame.sum _ fun a =>
      (h.slope_tame (fineSite p,μ) a).mul (tame_const (turnField p α μ a))
  exact Tame.sum _ fun s => Tame.sum _ fun a =>
    ((shift_smooth s a p α β).smul (h.map (Paper.deriv (p,s,a)))).tame

end ChargeLimit.LatticeWard
