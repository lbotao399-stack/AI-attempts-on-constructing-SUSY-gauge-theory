import LocalBounds.UnitHamiltonian

/-!
# The same sector in units of length r

The Hamiltonian, spectral cuts, and positive cone are rescaled on the
same domain. The vacuum and its uniqueness proof are unchanged.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose Continuum
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 155000
set_option maxRecDepth 4700

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e r : ℝ}
local notation "OpH" => H →L[ℂ] H

theorem Compose.unit_cut (s : Sector D) (hr : 0 < r) :
    EnergyCut ((r:ℂ) • s.energy) (fun e => s.P (e/r)) where
  domain e he := s.cut.domain _ (div_nonneg he hr.le)
  contract e he := s.cut.contract _ (div_nonneg he hr.le)
  hermitian e he := s.cut.hermitian _ (div_nonneg he hr.le)
  idem e he := s.cut.idem _ (div_nonneg he hr.le)
  reduce e he x := by
    rw [LinearMap.smul_apply,LinearMap.smul_apply,Submodule.coe_smul,Submodule.coe_smul,
      map_smul,s.cut.reduce _ (div_nonneg he hr.le)]
  low e he x hx := by
    rw [LinearMap.smul_apply,norm_smul,Complex.norm_real,Real.norm_of_nonneg hr.le]
    refine (mul_le_mul_of_nonneg_left (s.cut.low _ (div_nonneg he hr.le) x hx) hr.le).trans_eq ?_
    rw [← mul_assoc,mul_div_cancel₀ _ hr.ne']
  high e he x := by
    rw [LinearMap.smul_apply,Submodule.coe_smul,map_smul,← smul_sub,norm_smul,Complex.norm_real,
      Real.norm_of_nonneg hr.le]
    have h := mul_le_mul_of_nonneg_left (s.cut.high _ (div_nonneg he hr.le) x) hr.le
    rwa [← mul_assoc,mul_div_cancel₀ _ hr.ne'] at h
  right e he x h := by
    apply s.cut.right _ (div_nonneg he hr.le)
    intro u hu
    have k := h (u*r) ((div_lt_iff₀ hr).mp hu)
    rwa [mul_div_cancel_right₀ _ hr.ne'] at k

def Compose.unitSector (s : Sector D) (hr : 0 < r) : Sector D where
  G := (r:ℂ) • s.G
  self := scale_self_adjoint s.self hr
  smooth := scale_domain s hr
  energy := (r:ℂ) • s.energy
  action x := by
    obtain ⟨u,hu,hx⟩ := s.G.mem_graph_iff.mp (s.action x)
    refine ((r:ℂ) • s.G).mem_graph_iff.mpr ⟨u,hu,?_⟩
    exact congrArg (fun w : H => (r:ℂ) • w) hx
  P e := s.P (e/r)
  cut := unit_cut s hr
  exhaust x := (strong (unit_cut s hr) s.dense x).comp tendsto_natCast_atTop_atTop
  Ω := s.Ω
  unit := s.unit
  ground := by rw [LinearMap.smul_apply,s.ground,smul_zero]
  unique x hx := by
    apply s.unique x
    rw [LinearMap.smul_apply] at hx
    exact (smul_eq_zero.mp hx).resolve_left (Complex.ofReal_ne_zero.mpr hr.ne')

theorem Compose.unit_positive (s : Sector D) (hr : 0 < r)
    (pos : ∀ u : D, 0 ≤ (⟪u,s.energy u⟫_ℂ).re) (v : D) :
    0 ≤ (⟪v,(unitSector s hr).energy v⟫_ℂ).re := by
  change 0 ≤ (⟪v,(r:ℂ) • s.energy v⟫_ℂ).re
  rw [inner_smul_right,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact mul_nonneg hr.le (pos v)

theorem Compose.unit_right (s : Sector D) (hr : 0 < r) (he : 0 ≤ e) (A : Ops D) :
    (unitSector s hr).right he A = s.right (div_nonneg he hr.le) A := by
  ext v
  rfl

theorem Compose.unit_compress (s : Sector D) (hr : 0 < r) (he : 0 ≤ e) (A : Ops D) :
    (unitSector s hr).compress he A = s.compress (div_nonneg he hr.le) A := by
  ext v
  rfl

#print axioms XuGap.Compose.unit_cut
#print axioms XuGap.Compose.unit_positive
#print axioms XuGap.Compose.unit_right
#print axioms XuGap.Compose.unit_compress
end XuGap
