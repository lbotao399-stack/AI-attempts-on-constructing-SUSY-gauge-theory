import ChargeLimit.ModeSpeed
import ChargeLimit.ModePlane
import ChargeLimit.ModeBounds

/-! Exact spin-matrix slope and its limit along actual finite antiperiodic modes. -/
noncomputable section
open Paper Matrix Filter
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Dispersion

variable {N : ℕ+} {cut : Lattice N} {z : Phase} {u : Component N → ℂ} {i : Fin 4}

lemma symbol_zero (p : Momentum) : symbol (line p 0) = 0 := by
  rw [split]
  simp [scalar,vector,radius_zero,mass_zero,slash,sine_zero]

theorem velocity (p : Momentum) :
    HasDerivAt (fun t => symbol (line p t)) (slash p) 0 := by
  have he : HasDerivAt (fun t => slash (vector (line p t))) (slash p) 0 :=
    HasDerivAt.fun_sum fun i _ =>
      ((vector_deriv p i).ofReal_comp.const_mul Complex.I).smul_const (gamma i)
  simp_rw [split]
  simpa only [zero_smul,zero_add] using! ((scalar_deriv p).smul_const (1 : Spin)).add he

theorem long_wave (p : Momentum) :
    Tendsto (fun t : ℝ => t⁻¹ • symbol (line p t)) (𝓝[≠] 0) (𝓝 (slash p)) := by
  simpa only [zero_add,symbol_zero,sub_zero] using! (velocity p).tendsto_slope_zero

lemma mesh :
    Tendsto (fun N : ℕ+ => (N.val : ℝ)⁻¹) atTop (𝓝[≠] 0) := by
  have hn : Tendsto (fun N : ℕ+ => N.val) atTop atTop := by
    refine tendsto_atTop.2 fun n => ?_
    filter_upwards [eventually_ge_atTop (⟨n+1,by omega⟩ : ℕ+)] with N h
    change n+1 ≤ N.val at h
    omega
  exact (tendsto_inv_atTop_nhdsGT_zero.comp
    (tendsto_natCast_atTop_atTop.comp hn)).mono_right (nhdsGT_le_nhdsNE 0)

theorem discrete (l : Fin 4 → ℤ) :
    Tendsto (fun N : ℕ+ => (N.val : ℝ) • symbol (phase (angle N l)))
      atTop (𝓝 (slash (level l))) := by
  simpa only [Function.comp_def,inv_inv,line,angle] using! (long_wave (level l)).comp mesh

def observed (N : ℕ+) (cut : Lattice N) (l : Fin 4 → ℤ) : Spin :=
  Matrix.of fun s b =>
    (overlap cut (trivialField N) *ᵥ
      plane cut (phase (angle N l)) (fun _ => Pi.single b 1)) (cut+1,s,0)

theorem observed_eq (N : ℕ+) (cut : Lattice N) (l : Fin 4 → ℤ) :
    (2:ℝ) • observed N cut l = symbol (phase (angle N l)) := by
  ext s b
  have he := congrFun ((antiperiodic N l).plane_action cut (fun _ => Pi.single b 1)) (cut+1,s,0)
  simpa [observed,plane,wave_origin,Matrix.mulVec,dotProduct,Pi.single_apply] using he

theorem measured (l : Fin 4 → ℤ) (c : ∀ N : ℕ+, Lattice N) :
    Tendsto (fun N : ℕ+ => (N.val : ℝ) • observed N (c N) l) atTop
      (𝓝 ((1/2:ℝ) • slash (level l))) := by
  refine ((discrete l).const_smul (1/2:ℝ)).congr' ?_
  filter_upwards with N
  rw [← observed_eq N (c N) l,smul_comm (N.val:ℝ),smul_smul]
  norm_num

end ChargeLimit.Dispersion
