import WindowLog.Exponent

/-! Recover the energy from the selected affine rows with the same constants, crossing terms, and inactive completion. No constant is lost in centering. -/
namespace XuGap.WindowLog
noncomputable section
open scoped BigOperators

open ActualPrincipalGramSpectral851 ActualPhysicalWindowResidual851
open Matrix Filter Topology MeasureTheory
open scoped Matrix.Norms.Operator

variable {G : Type} [Fintype G] [DecidableEq G]
    {A C H U V : Matrix G G ℝ} {O : NativeWindowRoster G}
    {M a b q u : ℝ}
variable {g : ℝ} {z w j : G → ℝ}
open Sprint19 ActualSelectedGramWindowBinding851 ActualFullGramEnergy851
variable {I R : Type} [Fintype R] (W : Windows I G) (Y : Rows G R)

def energy (W : Windows I G) (Y : Rows G R) (w : G → ℝ) :=
  ((∑ r, (selectedLinearValue W Y r w + Y.f r)^2) +
    ∑ i ∈ Finset.univ \ W.active, (w i)^2) / 2

theorem source (w : G → ℝ) :
    fullSelectedSource W Y ⬝ᵥ w = ∑ r, selectedLinearValue W Y r w * Y.f r := by
  simp only [dotProduct,fullSelectedSource,selectedLinearValue,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))

theorem energy_eq (w : G → ℝ) :
    energy W Y w = form (fullSelectedGram W Y) (fullSelectedSource W Y) w +
      (∑ r, Y.f r ^ 2) / 2 := by
  rw [energy,form,actualGramEnergy,source]
  simp only [add_sq,mul_assoc (2 : ℝ),Finset.sum_add_distrib,← Finset.mul_sum]
  ring

theorem row_ratio {C : Matrix G G ℝ} (s : ‖fullSelectedGram W Y*C-1‖ < 1)
    (hg : 0 < g) (w z : G → ℝ) :
    let A := fullSelectedGram W Y
    (-(energy W Y (w + g • z) - energy W Y w) / g^2 + z ⬝ᵥ (C⁻¹ *ᵥ z) / 2) =
      linear g A w (fullSelectedSource W Y) ⬝ᵥ z +
        ∑' n : ℕ, z ⬝ᵥ (((-(A*C-1))^(n+1)*A) *ᵥ z) / 2 := by
  dsimp only
  rw [energy_eq,energy_eq,add_sub_add_right_eq_sub]
  exact ratio (fullGramHermitian W Y) s hg w z _

end
end XuGap.WindowLog
#print axioms XuGap.WindowLog.energy
#print axioms XuGap.WindowLog.source
#print axioms XuGap.WindowLog.energy_eq
#print axioms XuGap.WindowLog.row_ratio
