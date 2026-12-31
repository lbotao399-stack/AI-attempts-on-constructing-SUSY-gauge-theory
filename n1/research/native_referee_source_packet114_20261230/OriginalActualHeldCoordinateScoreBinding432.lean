import OriginalActualHeldScorePrice432
import OriginalActualHeldHaarScore432

/-! Original actual held substitution z_e=(a_e−abar_e)/g on
J_Gamma and fixed z on its complement. The true fixed selected
coordinate list is the one used in the Gaussian score polynomial;
the held velocity energy is charged only on J, not every factor. -/
noncomputable section
open Matrix Filter Topology
open scoped BigOperators
namespace XuGap.OriginalActualHeldCoordinateScoreBinding432
open OriginalActualHeldInverseQuadraticScore432 OriginalActualHeldHaarScore432
open OriginalActualHeldScorePrice432
variable {I:Type*} [Fintype I] [DecidableEq I]

def heldZ (J:Finset I) (g:ℝ) (a abar:ℝ→I→ℝ) (z0:I→ℝ) (x:ℝ) (i:I):ℝ:=
  if i∈J then (a x i-abar x i)/g else z0 i

def heldVelocity (J:Finset I) (g:ℝ) (a' abar':I→ℝ) (i:I):ℝ:=
  if i∈J then (a' i-abar' i)/g else 0

omit [Fintype I] in
theorem heldZ_derivative {J:Finset I} {g:ℝ} {a abar:ℝ→I→ℝ} {z0 a' abar':I→ℝ} {x:ℝ}
    (ha:∀ i∈J,HasDerivAt (fun t=>a t i) (a' i) x)
    (hb:∀ i∈J,HasDerivAt (fun t=>abar t i) (abar' i) x) (i:I):
    HasDerivAt (fun t=>heldZ J g a abar z0 t i) (heldVelocity J g a' abar' i) x:=by
  by_cases hi:i∈J
  · simp only [heldZ,heldVelocity,if_pos hi]
    exact ((ha i hi).sub (hb i hi)).div_const g
  · simpa [heldZ,heldVelocity,hi] using hasDerivAt_const x (z0 i)

theorem held_velocity_energy {J:Finset I} {g A B:ℝ} {a' abar':I→ℝ}
    (hg:0<g) (hA:0≤A) (hB:0≤B)
    (ha:∀ i∈J,|a' i|≤A) (hb:∀ i∈J,|abar' i|≤B):
    energy (heldVelocity J g a' abar')≤(J.card:ℝ)*((A+B)/g)^2:=by
  unfold energy heldVelocity
  rw [show (∑ i:I,(if i∈J then (a' i-abar' i)/g else 0)^2)=
      ∑ i∈J,((a' i-abar' i)/g)^2 by
    calc
      _=∑ i∈J,(if i∈J then (a' i-abar' i)/g else 0)^2:=by
        symm
        apply Finset.sum_subset (Finset.subset_univ J)
        intro i _ hi
        simp [hi]
      _=_:=Finset.sum_congr rfl (fun i hi=>by simp [hi])]
  calc
    _≤∑ _i∈J,((A+B)/g)^2:=by
      apply Finset.sum_le_sum
      intro i hi
      have he:|(a' i-abar' i)/g|≤(A+B)/g:=by
        rw [abs_div,abs_of_pos hg]
        exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add (ha i hi) (hb i hi))) hg.le
      exact sq_le_sq.mpr (by simpa [abs_of_nonneg (div_nonneg (add_nonneg hA hB) hg.le)] using he)
    _=_:=by simp

omit [DecidableEq I] in
theorem actual_full_score_price {H:Type*} [Fintype H]
    (a:ℂ) {Q C':Matrix I I ℝ} {K D V B:ℝ}
    (hQ:RC Q K) (hC:RC C' D) (hv:0≤V) (hB:0≤B) (z u:I→ℝ)
    (hvel:energy u≤V*(1+energy z))
    (j:H→ℝ→ℝ) (j':H→ℝ) (x:ℝ) (hJ:∀ h,|j' h/j h x|≤B):
    ‖heldScore a Q C' z u+(haarPrice j j' x:ℂ)‖≤
      ((Fintype.card I:ℝ)*K*D/2+‖a‖*(K*(1+V)+K*D*K)+(Fintype.card H:ℝ)*B)*(1+energy z):=by
  have h1:=actual_held_score_price a hQ hC hv z u hvel
  have h2:‖(haarPrice j j' x:ℂ)‖≤(Fintype.card H:ℝ)*B:=by
    rw [Complex.norm_real,Real.norm_eq_abs,haarPrice,abs_neg]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _≤∑ _h:H,B:=Finset.sum_le_sum fun h _=>hJ h
      _=_:=by simp
  have hz:0≤energy z:=Finset.sum_nonneg fun _ _=>sq_nonneg _
  have h3:=mul_nonneg (mul_nonneg (Nat.cast_nonneg (Fintype.card H)) hB) hz
  exact (norm_add_le _ _).trans (by nlinarith)

end XuGap.OriginalActualHeldCoordinateScoreBinding432
#print axioms XuGap.OriginalActualHeldCoordinateScoreBinding432.heldZ_derivative
#print axioms XuGap.OriginalActualHeldCoordinateScoreBinding432.held_velocity_energy
#print axioms XuGap.OriginalActualHeldCoordinateScoreBinding432.actual_full_score_price
