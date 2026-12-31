import ChargeLimit.ShellDivergence

/-! Compare the internal centered breaking to the actual raw auxiliary
breaking after integration. The contact-free current is left unprojected. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Separated
open Finite (MatrixZ letters)
open Center (undo ext product selectPart read)
open Cross (Small Far linkCost spinCost)
open Tail (ray)
open ScalarMass (Priced)
variable {N : ℕ+} {t β : ℝ} {κ : SU2 → ℝ} {U : GaugeField (N*2)} {k m : ℕ}
  {x : Lattice N} {Z : MatrixZ} {l : Fin k → Paper.Field} {y : Fin k → Lattice N}

open LatticeWard (Admissible Current divergence pair)
open Center (convertRaw remote)
variable {J : Current N}

def breaking (u v : ℂ) (e : Option Bool) (β : ℝ) (hc : IsCutoff κ)
    (J : Current N) (x : Lattice N) (α : Fin 4) : Equation.Mark N :=
  fun U => response u v e β hc x α U - (β/4:ℂ) • divergence J x α U

theorem comparison (hj : Admissible J) (hl : Local J) (u v : ℂ) (e : Option Bool)
    (β : ℝ) (hc : IsCutoff κ) (hp : Permitted N κ e) (hy : Function.Injective y)
    (hf : Far x y m) (hm : 1 < m) (α : Fin 4) :
    Center.Valid β κ (product (ext Z l y) (breaking u v e β hc J x α)) ∧
    read β κ (product (ext Z l y) (breaking u v e β hc J x α)) =
      read β κ (product (ext Z l y) (response u v e β hc x α)) +
      pair β κ (letters Z l y) (Equation.breaking u v β hc J x α) := by
  have h := (bound (Z:=Z) (l:=l) u v e β hc hp hy hf (by omega) α).valid
  have d := (LatticeWard.current_term (LatticeWard.smooth_letters Z l y) hj β hc x α).1
  have he : (fun U => undo N (product (ext Z l y) (breaking u v e β hc J x α) U)) =
      fun U => undo N (product (ext Z l y) (response u v e β hc x α) U) -
        (β/4:ℂ) • (letters Z l y U * divergence J x α U) := by
    funext U
    rw [product,breaking,mul_sub,mul_smul_comm,map_sub,map_smul,hl.undo_div Z l hf hm]
    rfl
  constructor
  · rw [Center.Valid,he]
    exact h.sub (d.scale _)
  rw [Center.read,he,LatticeWard.expect_sub h (d.scale _),LatticeWard.expect_scale,
    raw_break hj _ _ _ _ _ _ (hf.away (by omega)),sub_eq_add_neg]
  rfl

end ChargeLimit.Separated
