import LocalBounds.IntegerTable
import LocalBounds.BandRemainder
/-! Recover finite-band pairings from the weighted shell matrix.
The family is tied together by one sequence on the original domain. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff ENat
namespace XuGap
open Compose Continuum
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 210000
set_option maxRecDepth 5000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}

local notation "OpH" => H →L[ℂ] H

variable {n : ℕ} {M : ℝ} {X : ℕ → H →L[ℂ] H}

theorem Compose.integer_isolate (bnd : integerBound X M n) {j k : ℕ} {u v : D}
    (hu : u ∈ s.shell j) (hv : v ∈ s.shell k) :
    ⟪(u:H),integerTable s n X v⟫_ℂ = ⟪(u:H),shellMatrix s n (j,k) X v⟫_ℂ := by
  let L : (OpH) →L[ℂ] ℂ := (innerSL ℂ (u:H)).comp (ContinuousLinearMap.apply ℂ H (v:H))
  rw [integer_table_sum s bnd]
  change L (∑' p, shellMatrix s n p X) = L (shellMatrix s n (j,k) X)
  rw [L.map_tsum (shell_matrix_sum s bnd)]
  refine tsum_eq_single (j,k) ?_
  rintro ⟨a,b⟩ h
  change ⟪(u:H),shellMatrix s n (a,b) X v⟫_ℂ = 0
  rw [shell_matrix_apply,ContinuousLinearMap.smul_apply,← Complex.coe_smul,inner_smul_right]
  simp only [ContinuousLinearMap.mul_apply]
  rw [← ContinuousLinearMap.adjoint_inner_left,s.panel_self]
  by_cases ha : a = j
  · have hb : b ≠ k := fun hb => h (Prod.ext ha hb)
    have zero : s.panel b v = 0 := by
      rw [← s.in_shell.mp hv,← ContinuousLinearMap.mul_apply,s.disjoint hb]
      rfl
    rw [zero,map_zero,inner_zero_right,mul_zero]
  · have zero : s.panel a u = 0 := by
      rw [← s.in_shell.mp hu,← ContinuousLinearMap.mul_apply,s.disjoint ha]
      rfl
    rw [zero,inner_zero_left,mul_zero]

theorem Compose.integer_shell (bnd : integerBound X M n) {j k : ℕ} {u v : D}
    (hu : u ∈ s.shell j) (hv : v ∈ s.shell k) :
    ⟪energyWeight s (n+3) u,integerTable s n X (energyWeight s (n+3) v)⟫_ℂ =
      ⟪(u:H),X (j+k) v⟫_ℂ := by
  rw [weight_shell _ hu,weight_shell _ hv,← Complex.coe_smul,← Complex.coe_smul,
    map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
    integer_isolate bnd hu hv,shell_matrix_apply,ContinuousLinearMap.smul_apply,
    ← Complex.coe_smul,inner_smul_right]
  simp only [ContinuousLinearMap.mul_apply]
  rw [← ContinuousLinearMap.adjoint_inner_left,s.panel_self,s.in_shell.mp hu,s.in_shell.mp hv]
  simp only [tableWeight]
  rw [← mul_assoc,← mul_assoc,← Complex.ofReal_mul,← Complex.ofReal_mul,← mul_pow,
    mul_inv_cancel₀ (by positivity),Complex.ofReal_one,one_mul]

def Compose.integerLimit (s : Sector D) (W : ℕ → Ops D) (X : ℕ → OpH) : Prop :=
  ∀ k : ℕ, Tendsto (fun i => cutAt s ((k:ℝ)+1) (W i)) atTop (𝓝 (X k))

variable {W : ℕ → Ops D}

theorem Compose.integer_pair (lim : integerLimit s W X) (k : ℕ) {u v : D}
    (hu : s.P ((k:ℝ)+1) u = (u:H)) (hv : s.P ((k:ℝ)+1) v = (v:H)) :
    Tendsto (fun i => ⟪u,(W i).act v⟫_ℂ) atTop (𝓝 ⟪(u:H),X k v⟫_ℂ) := by
  have he : 0 < (k:ℝ)+1 := by positivity
  have p := band_pair_limit (s:=s) he (lim k) u v
  rwa [show s.cut.core he.le u = u from Subtype.ext hu,
    show s.cut.core he.le v = v from Subtype.ext hv] at p

theorem Compose.integer_shell_limit (lim : integerLimit s W X) (bnd : integerBound X M n)
    {j k : ℕ} {u v : D} (hu : u ∈ s.shell j) (hv : v ∈ s.shell k) :
    Tendsto (fun i => ⟪u,(W i).act v⟫_ℂ) atTop
      (𝓝 ⟪energyWeight s (n+3) u,integerTable s n X (energyWeight s (n+3) v)⟫_ℂ) := by
  rw [integer_shell bnd hu hv]
  apply integer_pair lim (j+k)
  · have e : (j:ℝ)+1 ≤ ((j+k:ℕ):ℝ)+1 := by simp
    rw [← s.in_shell.mp hu,← ContinuousLinearMap.mul_apply,(s.panel_high j e).1]
  · have e : (k:ℝ)+1 ≤ ((j+k:ℕ):ℝ)+1 := by simp
    rw [← s.in_shell.mp hv,← ContinuousLinearMap.mul_apply,(s.panel_high k e).1]

#print axioms XuGap.Compose.integer_isolate
#print axioms XuGap.Compose.integer_shell
#print axioms XuGap.Compose.integer_pair
#print axioms XuGap.Compose.integer_shell_limit
end XuGap
