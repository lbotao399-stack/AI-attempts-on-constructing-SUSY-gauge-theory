import LocalBounds.Timelike

/-!
Reparametrize the same spectral family at u/r. This changes the unit
of the Hamiltonian by r and both supercharges by its positive square
root. In particular the high and right-continuity laws are transported.
-/
noncomputable section
open MeasureTheory Set Topology Filter
open scoped InnerProductSpace ENNReal ComplexConjugate
namespace XuGap

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4600

local notation "lo" => 𝓝[>] (0:ℝ)

variable {r u j L : ℝ}

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {A : Module.End ℂ D} {P : ℝ → H →L[ℂ] H}


theorem Compose.radius_cut (hr : 0 < r) (cut : EnergyCut A P) :
    EnergyCut ((r:ℂ) • A) (fun u => P (u/r)) where
  domain u hu := cut.domain _ (div_nonneg hu hr.le)
  contract u hu := cut.contract _ (div_nonneg hu hr.le)
  hermitian u hu := cut.hermitian _ (div_nonneg hu hr.le)
  idem u hu := cut.idem _ (div_nonneg hu hr.le)
  reduce u hu x := by
    simp only [LinearMap.smul_apply,Submodule.coe_smul_of_tower,map_smul,
      cut.reduce _ (div_nonneg hu hr.le)]
  low u hu x hx := by
    rw [LinearMap.smul_apply,norm_smul,Complex.norm_real,Real.norm_of_nonneg hr.le]
    calc
      _ ≤ r * (u/r * ‖x‖) := mul_le_mul_of_nonneg_left
        (cut.low _ (div_nonneg hu hr.le) x hx) hr.le
      _ = u * ‖x‖ := by rw [← mul_assoc,mul_div_cancel₀ _ hr.ne']
  high u hu x := by
    simp only [LinearMap.smul_apply,Submodule.coe_smul_of_tower,map_smul,← smul_sub,
      norm_smul,Complex.norm_real,Real.norm_of_nonneg hr.le]
    have h := mul_le_mul_of_nonneg_left (cut.high _ (div_nonneg hu hr.le) x) hr.le
    rwa [← mul_assoc,mul_div_cancel₀ _ hr.ne'] at h
  right u hu x hx := by
    apply cut.right _ (div_nonneg hu hr.le)
    intro t ht
    have h := hx (t*r) ((div_lt_iff₀ hr).mp ht)
    rwa [mul_div_cancel_right₀ _ hr.ne'] at h

theorem Compose.radius_bispinor (S : Superalgebra D) (r : ℝ) (i k : Fin 2) :
    bispinor (fun μ => (r:ℂ) • S.P μ) i k = (r:ℂ) • bispinor S.P i k := by
  simp only [bispinor]
  split_ifs <;> simp only [smul_add,smul_sub,smul_comm Complex.I (r:ℂ)]

theorem Compose.radius_sqrt (hr : 0 < r) :
    (Real.sqrt r : ℂ) * (Real.sqrt r : ℂ) = r := by
  rw [← Complex.ofReal_mul,Real.mul_self_sqrt hr.le]

def Compose.radiusAlgebra (hr : 0 < r) (S : Superalgebra D) : Superalgebra D where
  dense := S.dense
  P i := (r:ℂ) • S.P i
  Q i := (Real.sqrt r : ℂ) • S.Q i
  bar i := (Real.sqrt r : ℂ) • S.bar i
  «adj» i x y := by
    simp only [LinearMap.smul_apply,inner_smul_left,inner_smul_right,
      Complex.conj_ofReal,S.adj]
  mixed i k := by
    simp only [smul_mul_assoc,mul_smul_comm,smul_smul,radius_sqrt hr]
    rw [← smul_add,S.mixed,radius_bispinor,smul_comm]
  qq i k := by
    simp only [smul_mul_assoc,mul_smul_comm,smul_smul,← smul_add,S.qq,smul_zero]
  bb i k := by
    simp only [smul_mul_assoc,mul_smul_comm,smul_smul,← smul_add,S.bb,smul_zero]
  commQ μ i := ((S.commQ μ i).smul_left _).smul_right _
  commBar μ i := ((S.commBar μ i).smul_left _).smul_right _

theorem Compose.radius_charges (hr : 0 < r) (S : Superalgebra D)
    (cut : EnergyCut (S.P 0) P) (hu : 0 ≤ u) (i : Fin 2) :
    (radiusAlgebra hr S).cutQ (radius_cut hr cut) hu i =
        (Real.sqrt r : ℂ) • S.cutQ cut (div_nonneg hu hr.le) i ∧
    (radiusAlgebra hr S).cutBar (radius_cut hr cut) hu i =
        (Real.sqrt r : ℂ) • S.cutBar cut (div_nonneg hu hr.le) i :=
  ⟨ContinuousLinearMap.ext fun _ => rfl,ContinuousLinearMap.ext fun _ => rfl⟩

#print axioms XuGap.Compose.radius_cut
#print axioms XuGap.Compose.radius_bispinor
#print axioms XuGap.Compose.radius_sqrt
#print axioms XuGap.Compose.radius_charges
end XuGap
