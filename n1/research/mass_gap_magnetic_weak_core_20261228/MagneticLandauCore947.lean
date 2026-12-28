import XuGap.MagneticLandauGap947
import XuGap.MagneticLandauWeakKernel947
namespace XuGap.MagneticLandauCore947
noncomputable section
open MeasureTheory
open scoped ENNReal InnerProductSpace

def core : Submodule ℂ (ℝ→ℂ) where
  carrier := {f | ContDiff ℝ 1 f ∧ HasCompactSupport f}
  zero_mem' := ⟨contDiff_const,HasCompactSupport.zero⟩
  add_mem' := by
    intro f g hf hg
    exact ⟨hf.1.add hg.1,hf.2.add hg.2⟩
  smul_mem' := by
    intro c f hf
    exact ⟨contDiff_const.mul hf.1, hf.2.mul_left (f:=fun _ => c)⟩

def evalCore (v : core) : Lp ℂ 2 (volume : Measure ℝ) :=
  (v.2.1.continuous.memLp_of_hasCompactSupport v.2.2).toLp v.1

def adjCore (a : ℝ) (v : core) : ℝ→ℂ :=
  fun x => -(deriv v.1 x)+(a*x) • v.1 x

theorem adjCore_continuous (a:ℝ) (v:core) : Continuous (adjCore a v) := by
  exact ((contDiff_one_iff_deriv.mp v.2.1).2).neg.add
    ((continuous_const.mul continuous_id).smul v.2.1.continuous)

theorem adjCore_support (a:ℝ) (v:core) : HasCompactSupport (adjCore a v) := by
  have h1 : HasCompactSupport (fun x => -(deriv v.1 x)) := by
    have hh : HasCompactSupport (fun x => (-1:ℂ)*deriv v.1 x) := v.2.2.deriv.mul_left (f:=fun _ => (-1:ℂ))
    simpa only [neg_one_mul] using hh
  have h2 : HasCompactSupport (fun x => (a*x) • v.1 x) := v.2.2.smul_left (f:=fun x => a*x)
  exact HasCompactSupport.add h1 h2

def adjLp (a:ℝ) (v:core) : Lp ℂ 2 (volume : Measure ℝ) :=
  ((adjCore_continuous a v).memLp_of_hasCompactSupport (adjCore_support a v)).toLp (adjCore a v)

theorem adjCore_add (a:ℝ) (u v:core) :
    adjCore a (u+v) = adjCore a u + adjCore a v := by
  funext x
  change -(deriv (fun t => u.1 t+v.1 t) x)+(a*x) • (u.1 x+v.1 x)=_
  rw [deriv_add (u.2.1.differentiable (by norm_num) x) (v.2.1.differentiable (by norm_num) x)]
  unfold adjCore
  rw [Pi.add_apply,smul_add]
  abel

theorem adjCore_smul (a:ℝ) (c:ℂ) (v:core) :
    adjCore a (c • v)=c • adjCore a v := by
  funext x
  change -(deriv (fun t => c*v.1 t) x)+(a*x) • (c*v.1 x)=_
  rw [deriv_const_mul c (v.2.1.differentiable (by norm_num) x)]
  unfold adjCore
  simp only [Pi.smul_apply,smul_eq_mul,Complex.real_smul]
  ring

def adjLinear (a:ℝ) : core →ₗ[ℂ] Lp ℂ 2 (volume : Measure ℝ) where
  toFun := adjLp a
  map_add' := by
    intro u v
    unfold adjLp
    rw [←MemLp.toLp_add]
    apply MemLp.toLp_congr
    exact Filter.Eventually.of_forall (congrFun (adjCore_add a u v))
  map_smul' := by
    intro c v
    unfold adjLp
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp ((adjCore_continuous a (c • v)).memLp_of_hasCompactSupport (adjCore_support a (c • v))),
      Lp.coeFn_smul c ((adjCore_continuous a v).memLp_of_hasCompactSupport (adjCore_support a v)).toLp,
      MemLp.coeFn_toLp ((adjCore_continuous a v).memLp_of_hasCompactSupport (adjCore_support a v))] with x hx hy hz
    simp only [RingHom.id_apply] at *
    rw [hx,hy,Pi.smul_apply,hz]
    exact congrFun (adjCore_smul a c v) x


theorem toLp_norm_sq (f : ℝ→ℂ) (hf : MemLp f 2 volume) :
    ‖hf.toLp f‖^2 = ∫ x, ‖f x‖^2 := by
  rw [←real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx,real_inner_self_eq_norm_sq]

/-- The real integral core coercivity is exactly the Hilbert L² floor on
the actual complex compact-test submodule. -/
theorem adjLinear_floor (a:ℝ) (ha:0 < a) (v:core) :
    Real.sqrt (2*a)*‖evalCore v‖ ≤ ‖adjLinear a v‖ := by
  have h := XuGap.MagneticLandauGap947.oscillator_adjoint_core_floor a v.1 (deriv v.1)
    (fun x => (v.2.1.differentiable (by norm_num) x).hasDerivAt)
    ((contDiff_one_iff_deriv.mp v.2.1).2) v.2.2
  change 2*a*(∫ x, ‖v.1 x‖^2) ≤ ∫ x, ‖adjCore a v x‖^2 at h
  have h1 : ‖evalCore v‖^2=∫ x, ‖v.1 x‖^2 := toLp_norm_sq _ _
  have h2 : ‖adjLinear a v‖^2=∫ x, ‖adjCore a v x‖^2 :=
    toLp_norm_sq _ ((adjCore_continuous a v).memLp_of_hasCompactSupport (adjCore_support a v))
  rw [←h1,←h2] at h
  have hs := Real.sq_sqrt (show 0 ≤ 2*a by positivity)
  have hh : (Real.sqrt (2*a)*‖evalCore v‖)^2 ≤ ‖adjLinear a v‖^2 := by
    rw [mul_pow,hs]
    exact h
  nlinarith [norm_nonneg (adjLinear a v), Real.sqrt_nonneg (2*a),norm_nonneg (evalCore v)]



/-- A real compact C¹ test defines an actual complex compact core vector. -/
def realCore (φ : ℝ→ℝ) (hd : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ) : core :=
  ⟨fun x => (φ x:ℂ),Complex.ofRealCLM.contDiff.comp hd,hs.comp_left (g:=Complex.ofReal) Complex.ofReal_zero⟩

theorem realCore_adj (a : ℝ) (φ : ℝ→ℝ) (hd : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ) (x : ℝ) :
    adjCore a (realCore φ hd hs) x = ((-(deriv φ x)+a*x*φ x : ℝ):ℂ) := by
  have h := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x ((hd.differentiable (by norm_num) x).hasDerivAt)).deriv
  have he : deriv (fun t => (φ t:ℂ)) x = ((deriv φ x : ℝ):ℂ) := h
  unfold adjCore
  change -deriv (fun t => (φ t:ℂ)) x+(a*x) • (φ x:ℂ)=_
  rw [he,Complex.real_smul]
  push_cast
  rfl

/-- Every vector orthogonal to the *actual compact test adjoint range*
satisfies the weak annihilation equation, hence is a Gaussian a.e. -/
theorem adj_range_orth_gaussian (a : ℝ) (u : Lp ℂ 2 (volume : Measure ℝ))
    (hu : u ∈ (LinearMap.range (adjLinear a))ᗮ) :
    ∃ c:ℂ, ∀ᵐ x ∂volume, u x = Real.exp (-a*x^2/2) • c := by
  apply XuGap.MagneticLandauWeakKernel947.oscillator_weak_kernel a (fun x => u x)
    ((Lp.memLp u).locallyIntegrable (by norm_num))
  intro φ hd hs
  let v := realCore φ hd hs
  have hz := ((Submodule.mem_orthogonal _ _).mp hu) (adjLinear a v) ⟨v,rfl⟩
  rw [L2.inner_def] at hz
  have he : (∫ x, ⟪(adjLinear a v) x,u x⟫_ℂ) =
      ∫ x, -(deriv φ x-a*x*φ x) • u x := by
    apply integral_congr_ae
    have hLp : (fun x => (adjLinear a v) x) =ᶠ[ae volume] adjCore a v :=
      MemLp.coeFn_toLp ((adjCore_continuous a v).memLp_of_hasCompactSupport (adjCore_support a v))
    filter_upwards [hLp] with x hx
    rw [hx,realCore_adj,RCLike.inner_apply']
    rw [Complex.conj_ofReal]
    rw [Complex.real_smul]
    congr 1
    push_cast
    ring
  rw [he] at hz
  simp_rw [neg_smul,integral_neg] at hz
  exact neg_eq_zero.mp hz



/-- Maximal-domain complement floor from the original compact adjoint
tests. No density of smooth approximation in the graph norm is assumed:
duality extends the bound to the closure of the actual adjoint range. -/
theorem maximal_annihilator_gap (a : ℝ) (ha : 0 < a)
    (u h : Lp ℂ 2 (volume : Measure ℝ))
    (hweak : ∀ v : core, ⟪adjLinear a v,u⟫_ℂ=⟪evalCore v,h⟫_ℂ)
    (horth : ∀ w : Lp ℂ 2 (volume : Measure ℝ),
      (∃ c:ℂ, ∀ᵐ x ∂volume, w x = Real.exp (-a*x^2/2) • c) →
      ⟪w,u⟫_ℂ=0) :
    Real.sqrt (2*a)*‖u‖ ≤ ‖h‖ := by
  let R := LinearMap.range (adjLinear a)
  let g := Real.sqrt (2*a)
  have hg : 0 < g := Real.sqrt_pos.mpr (by positivity)
  have hu : u∈Rᗮᗮ := by
    apply (Submodule.mem_orthogonal _ _).mpr
    intro w hw
    exact horth w (adj_range_orth_gaussian a w hw)
  rw [Submodule.orthogonal_orthogonal_eq_closure] at hu
  have hclosed : IsClosed {v : Lp ℂ 2 (volume : Measure ℝ) | g*‖⟪v,u⟫_ℂ‖ ≤ ‖v‖*‖h‖} := by
    apply isClosed_le
    · exact continuous_const.mul ((continuous_id.inner continuous_const).norm)
    · exact continuous_id.norm.mul continuous_const
  have hs : (R : Set (Lp ℂ 2 (volume : Measure ℝ))) ⊆
      {v : Lp ℂ 2 (volume : Measure ℝ) | g*‖⟪v,u⟫_ℂ‖ ≤ ‖v‖*‖h‖} := by
    intro w hw
    obtain ⟨v,rfl⟩ := hw
    change g*‖⟪adjLinear a v,u⟫_ℂ‖ ≤ ‖adjLinear a v‖*‖h‖
    rw [hweak]
    calc
      _ ≤ g*(‖evalCore v‖*‖h‖) :=
        mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) hg.le
      _ = (g*‖evalCore v‖)*‖h‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (adjLinear_floor a ha v) (norm_nonneg h)
  have hbound := closure_minimal hs hclosed hu
  change g*‖⟪u,u⟫_ℂ‖ ≤ ‖u‖*‖h‖ at hbound
  rw [inner_self_eq_norm_sq_to_K,norm_pow] at hbound
  change g * ‖((‖u‖:ℝ):ℂ)‖^2 ≤ ‖u‖*‖h‖ at hbound
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg u)] at hbound
  by_cases hn : ‖u‖=0
  · simp [hn]
  · have hp : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn)
    have hh : (g*‖u‖)*‖u‖ ≤ ‖h‖*‖u‖ := by
      calc
        _ = g*‖u‖^2 := by ring
        _ ≤ _ := by simpa only [mul_comm ‖h‖ ‖u‖] using hbound
    exact (mul_le_mul_right hp).mp hh

end
end XuGap.MagneticLandauCore947
#print axioms XuGap.MagneticLandauCore947.adjCore_continuous
#print axioms XuGap.MagneticLandauCore947.adjCore_support
#print axioms XuGap.MagneticLandauCore947.adjCore_add
#print axioms XuGap.MagneticLandauCore947.adjCore_smul
#print axioms XuGap.MagneticLandauCore947.adjLinear

#print axioms XuGap.MagneticLandauCore947.toLp_norm_sq
#print axioms XuGap.MagneticLandauCore947.adjLinear_floor

#print axioms XuGap.MagneticLandauCore947.realCore_adj
#print axioms XuGap.MagneticLandauCore947.adj_range_orth_gaussian

#print axioms XuGap.MagneticLandauCore947.maximal_annihilator_gap
