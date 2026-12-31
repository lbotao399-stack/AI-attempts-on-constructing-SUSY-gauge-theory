import ChargeLimit.WardLinear
import ChargeLimit.DisjointWords

/-! Contact at one mixed letter. Even with arbitrary mixing the
support is exactly localized to the given site in the sense below. -/
noncomputable section
open Paper Matrix MeasureTheory
namespace ChargeLimit.LatticeWard
open ChargeLimit.Finite Contact
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ} {Z : MatrixZ} {k : ℕ}
variable {O A B : Observable N} {x : Fin k → Lattice N} {l : Fin k → Paper.Field}

def tangent (β : ℝ) (α : Fin 4) (Z : MatrixZ) (y : Lattice N) (m : Paper.Field) :
    Observable N :=
  variation β y α (fun U => Finite.mixed Z y U m)

theorem mixed_rule (β : ℝ) (α : Fin 4) (Z : MatrixZ) (y p : Lattice N) (m : Paper.Field)
    (U : GaugeField (N*2)) :
    variation β p α (fun U => Finite.mixed Z y U m) U =
      ∑ j, Z m j • variation β p α (fun V => latticeField y V j) U := by
  rw [show (fun U => Finite.mixed Z y U m) =
    (fun U => ∑ j, Z m j • latticeField y U j) from rfl,
    variation_sum _ (F:=fun j U => Z m j • latticeField y U j)
      (fun j => (smooth_const _).smul (field_smooth y j))]
  exact Finset.sum_congr rfl fun j _ => variation_scale (field_smooth y j) _ _ _ _ _

theorem one_site (β : ℝ) (α : Fin 4) (Z : MatrixZ) (y p : Lattice N) (m : Paper.Field)
    (U : GaugeField (N*2)) :
    variation β p α (fun U => Finite.mixed Z y U m) U =
      if p = y then tangent β α Z y m U else 0 := by
  split
  · next h => subst p; rfl
  next h => simp [mixed_rule,variation_far h]

lemma smooth_letters (Z : MatrixZ) (l : Fin k → Paper.Field) (x : Fin k → Lattice N) :
    Smooth (letters Z l x) := by
  have he := smooth_literal Z (sites l x)
  simp only [sites_literal] at he
  exact he

lemma tangent_tame (β : ℝ) (α : Fin 4) (Z : MatrixZ) (y : Lattice N) (m : Paper.Field) :
    Tame (tangent β α Z y m) :=
  variation_tame (smooth_mixed Z y m) _ _ _

theorem unit (β : ℝ) (p : Lattice N) (α : Fin 4) (U : GaugeField (N*2)) :
    variation β p α (fun _ => 1) U = 0 := by
  simp [variation,linkSlope_const,Paper.deriv_one]

end ChargeLimit.LatticeWard
