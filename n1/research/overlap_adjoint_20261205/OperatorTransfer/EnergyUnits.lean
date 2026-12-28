import XuGap.ChargeSpectrum
import XuGap.TensorGap
import Mathlib.Analysis.InnerProductSpace.LinearPMap

/-!
# A change of energy units on the same Hilbert space

The projection at E in the new units is the old projection at E/r.
All projection statements include E = 0.
-/
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped InnerProductSpace
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 5000

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {r : ℝ} {P : ℝ → (H →L[ℂ] H)}
    {G : Module.End ℂ D}

theorem cut (c : EnergyCut G P) (hr : 0 < r) :
    EnergyCut ((r : ℂ) • G) (fun e => P (e/r)) where
  domain _ he := c.domain _ (div_nonneg he hr.le)
  contract _ he := c.contract _ (div_nonneg he hr.le)
  hermitian _ he := c.hermitian _ (div_nonneg he hr.le)
  idem _ he := c.idem _ (div_nonneg he hr.le)
  reduce e he x := by
    simp only [LinearMap.smul_apply,Submodule.coe_smul_of_tower,map_smul]
    exact congrArg (fun y : H => (r:ℂ) • y) (c.reduce _ (div_nonneg he hr.le) x)
  low e he x h := by
    rw [LinearMap.smul_apply,norm_smul,Complex.norm_real,Real.norm_of_nonneg hr.le]
    exact (mul_le_mul_of_nonneg_left (c.low _ (div_nonneg he hr.le) x h) hr.le).trans_eq
      (by rw [← mul_assoc,mul_div_cancel₀ _ hr.ne'])
  high e he x := by
    simp only [LinearMap.smul_apply,Submodule.coe_smul_of_tower,map_smul,← smul_sub,
      norm_smul,Complex.norm_real,Real.norm_of_nonneg hr.le]
    have h := mul_le_mul_of_nonneg_left (c.high (e/r) (div_nonneg he hr.le) x) hr.le
    rwa [← mul_assoc,mul_div_cancel₀ _ hr.ne'] at h
  right e he x h := by
    apply c.right _ (div_nonneg he hr.le) x
    intro t ht
    have a := h (t*r) ((div_lt_iff₀ hr).mp ht)
    rwa [mul_div_cancel_right₀ _ hr.ne'] at a

def move (T : Translations H) (r : ℝ) : Translations H where
  L x := T.L (r • x)
  R x := T.R (r • x)
  l0 := by rw [smul_zero,T.l0]
  r0 := by rw [smul_zero,T.r0]
  mulL x y := by rw [smul_add,T.mulL]
  mulR x y := by rw [smul_add,T.mulR]
  diffL := T.diffL.comp ((differentiable_const r).smul differentiable_id)
  diffR := T.diffR.comp ((differentiable_const r).smul differentiable_id)
  normL _ := T.normL _
  normR _ := T.normR _

theorem at_origin {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Spacetime → F} {a : F} {v : Spacetime}
    (h : HasLineDerivAt ℝ f a 0 v) (c : ℝ) :
    HasLineDerivAt ℝ (fun x => f (c • x)) (c • a) 0 v := by
  have ht := h.smul c
  simpa only [HasLineDerivAt,zero_add,smul_comm c] using ht

theorem exhaust (c : EnergyCut G P)
    (nest : ∀ a b, 0 ≤ a → a ≤ b → ∀ x, P b (P a x) = P a x)
    (limit : ∀ x, Tendsto (fun n : ℕ => P n x) atTop (𝓝 x))
    (hr : 0 < r) (x : H) :
    Tendsto (fun n : ℕ => P (n/r) x) atTop (𝓝 x) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨j,hj⟩ := (Metric.tendsto_nhds.mp (limit x) (ε/2) (by positivity)).exists
  obtain ⟨n,hn⟩ := exists_nat_gt ((j:ℝ)*r)
  filter_upwards [eventually_ge_atTop n] with t ht
  have h : (j:ℝ) ≤ t/r := (le_div_iff₀ hr).mpr
    (hn.le.trans (by exact_mod_cast ht))
  have e : P (t/r) x - x = P (t/r) (x-P j x) + (P j x-x) := by
    rw [map_sub,nest _ _ (Nat.cast_nonneg j) h]
    abel
  rw [dist_eq_norm,e]
  have b : ‖P (t/r) (x-P j x)‖ ≤ ‖x-P j x‖ :=
    ((P (t/r)).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (c.contract _ (by positivity)))
  rw [norm_sub_rev] at b
  rw [dist_eq_norm] at hj
  exact (norm_add_le _ _).trans_lt (by linarith)

variable [CompleteSpace H] {A : H →ₗ.[ℂ] H}

theorem self (ha : IsSelfAdjoint A) (hr : 0 < r) :
    IsSelfAdjoint ((r:ℂ) • A) := by
  let B := (r:ℂ) • A
  have hs : A.IsFormalAdjoint A := by
    have h := LinearPMap.adjoint_isFormalAdjoint ha.dense_domain
    rwa [show A.adjoint = A from ha] at h
  have ht : B.IsFormalAdjoint B := by
    intro x y
    change ⟪(r:ℂ) • A x,(y:H)⟫_ℂ = ⟪(x:H),(r:ℂ) • A y⟫_ℂ
    rw [inner_smul_left,inner_smul_right,Complex.conj_ofReal,hs x y]
  have hd : Dense (B.domain : Set H) := ha.dense_domain
  have h := LinearPMap.adjoint_isFormalAdjoint hd
  have hi : A.IsFormalAdjoint ((r:ℂ)⁻¹ • B.adjoint) := by
    intro x y
    have e := h.symm x y
    change ⟪(r:ℂ) • A x,(y:H)⟫_ℂ = ⟪(x:H),B.adjoint y⟫_ℂ at e
    change ⟪A x,(y:H)⟫_ℂ = ⟪(x:H),(r:ℂ)⁻¹ • B.adjoint y⟫_ℂ
    rw [inner_smul_right,← e,inner_smul_left,Complex.conj_ofReal,
      inv_mul_cancel_left₀ (by exact_mod_cast hr.ne' : (r:ℂ) ≠ 0)]
  have hl := hi.le_adjoint ha.dense_domain
  rw [show A.adjoint = A from ha] at hl
  exact (LinearPMap.eq_of_le_of_domain_eq (ht.le_adjoint hd)
    (le_antisymm (ht.le_adjoint hd).1 hl.1)).symm

#print axioms XuGap.EnergyUnits.cut
#print axioms XuGap.EnergyUnits.at_origin
#print axioms XuGap.EnergyUnits.exhaust
#print axioms XuGap.EnergyUnits.self
end EnergyUnits
end XuGap
