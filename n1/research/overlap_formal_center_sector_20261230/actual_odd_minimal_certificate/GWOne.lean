import OddCartan

/-! A strict trial bound and a complementary lower bound for D†D
force an exact, simple zero of the safe half-overlap. The trial vector
and the vector defining the hyperplane may differ. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {I : Type} [Fintype I] [DecidableEq I]

theorem spectral_trial (S : Op I) (hs : IsSelfAdjoint S) (t : ℝ) (v : I → ℂ)
    (trial : (star v ⬝ᵥ S *ᵥ v).re < t * (star v ⬝ᵥ v).re) :
    ∃ (r : ℝ) (x : I → ℂ), r < t ∧ x ≠ 0 ∧ S *ᵥ x = (r:ℂ) • x := by
  obtain ⟨V,d,hd⟩ := spectral_exists S hs
  have some_lt : ∃ i, d i < t := by
    by_contra! bad
    have lower : t • (1 : Op I) ≤ S := by
      rw [hd,← spectral_one V,spectral_smul,spectral_le]
      intro i
      simpa using bad i
    have q := (Matrix.le_iff.mp lower).re_dotProduct_nonneg v
    change 0 ≤ (star v ⬝ᵥ (S - t • (1 : Op I)) *ᵥ v).re at q
    rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_sub,
      dotProduct_smul,Complex.sub_re,Complex.smul_re,smul_eq_mul] at q
    exact trial.not_ge (sub_nonneg.mp q)
  obtain ⟨i,lt⟩ := some_lt
  let e : I → ℂ := Pi.single i 1
  have act : Matrix.diagonal (fun j => (d j:ℂ)) *ᵥ e = (d i:ℂ) • e := by
    funext j
    by_cases b : j = i <;> simp [Matrix.mulVec_diagonal,e,b]
  refine ⟨d i,V.val *ᵥ e,lt,?_,?_⟩
  · intro z
    have q := congrArg (fun w => star V.val *ᵥ w) z
    rw [Matrix.mulVec_mulVec,V.property.1,Matrix.one_mulVec,Matrix.mulVec_zero] at q
    have b := congrFun q i
    simp [e] at b
  rw [hd,spectral,twist_formula,Matrix.mulVec_mulVec,Matrix.mul_assoc,V.property.1,
    Matrix.mul_one,← Matrix.mulVec_mulVec,act,Matrix.mulVec_smul]

open scoped ComplexOrder in
omit [DecidableEq I] in
theorem mode_separation (S : Op I) (u : I → ℂ) (t r : ℝ)
    (gap : ∀ w : I → ℂ, star u ⬝ᵥ w = 0 →
      t * (star w ⬝ᵥ w).re ≤ (star w ⬝ᵥ S *ᵥ w).re)
    (lt : r < t) (w : I → ℂ) (mode : S *ᵥ w = (r:ℂ) • w)
    (perp : star u ⬝ᵥ w = 0) : w = 0 := by
  by_contra ne
  have pos : 0 < (star w ⬝ᵥ w).re := (Complex.pos_iff.mp
    (lt_of_le_of_ne (dotProduct_star_self_nonneg w)
      (Ne.symm (mt dotProduct_star_self_eq_zero.mp ne)))).1
  have e := gap w perp
  rw [mode,dotProduct_smul,smul_eq_mul,Complex.re_ofReal_mul] at e
  exact (mul_lt_mul_of_pos_right lt pos).not_ge e

omit [DecidableEq I] in
theorem low_mode_line (S : Op I) (u : I → ℂ) (t r : ℝ)
    (gap : ∀ w : I → ℂ, star u ⬝ᵥ w = 0 →
      t * (star w ⬝ᵥ w).re ≤ (star w ⬝ᵥ S *ᵥ w).re)
    (lt : r < t) (x : I → ℂ) (nonzero : x ≠ 0) (xe : S *ᵥ x = (r:ℂ) • x)
    (y : I → ℂ) (ye : S *ᵥ y = (r:ℂ) • y) :
    ∃ a : ℂ, a • x = y := by
  have nz : star u ⬝ᵥ x ≠ 0 :=
    fun h => nonzero (mode_separation S u t r gap lt x xe h)
  let a := (star u ⬝ᵥ y) / (star u ⬝ᵥ x)
  refine ⟨a,sub_eq_zero.mp (mode_separation S u t r gap lt _ ?_ ?_)⟩
  · rw [Matrix.mulVec_sub,Matrix.mulVec_smul,xe,ye,smul_sub,smul_comm a]
  rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,div_mul_cancel₀ _ nz,sub_self]

variable [Nonempty I]

/-- On a simple energy eigenspace both D and Γ act by scalars. Thus D and D†
agree there, so the GW relation leaves only energy zero or one. -/
theorem gw_mode_zero (W : WilsonFrame I) (safe : Safe W.H)
    (r : ℝ) (h1 : r < 1) (x : I → ℂ)
    (xe : (star W.overlap * W.overlap) *ᵥ x = (r:ℂ) • x)
    (line : ∀ y : I → ℂ, (star W.overlap * W.overlap) *ᵥ y = (r:ℂ) • y →
      ∃ a : ℂ, a • x = y) : W.overlap *ᵥ x = 0 := by
  let D := W.overlap
  let G := W.chir
  let S := star D * D
  have normal : star D * D = D * star D := frame_normal W safe
  have g1 : D * G = G * star D := gamma_star W safe
  have g2 : G * D = star D * G := star_gamma W safe
  have sg : S * G = G * S := by
    rw [show S = star D * D from rfl,mul_assoc,g1,← mul_assoc,← g2,mul_assoc,← normal]
  have sd : S * D = D * S := by
    rw [show S = star D * D from rfl,← mul_assoc D,← normal]
  have eigen : S *ᵥ x = (r:ℂ) • x := xe
  have preserve (A : Op I) (h : S * A = A * S) : ∃ a : ℂ, a • x = A *ᵥ x := by
    apply line
    change S *ᵥ (A *ᵥ x) = _
    rw [Matrix.mulVec_mulVec,h,← Matrix.mulVec_mulVec,eigen,Matrix.mulVec_smul]
  obtain ⟨a,ha⟩ := preserve D sd
  obtain ⟨b,hb⟩ := preserve G sg
  have eq : G *ᵥ (D *ᵥ x) = G *ᵥ (star D *ᵥ x) := by
    calc
      _ = D *ᵥ (G *ᵥ x) := by
        rw [← ha,← hb,Matrix.mulVec_smul,Matrix.mulVec_smul,← ha,← hb,smul_comm]
      _ = _ := by rw [Matrix.mulVec_mulVec,g1,← Matrix.mulVec_mulVec]
  have same : D *ᵥ x = star D *ᵥ x := by
    have e := congrArg (fun v => G *ᵥ v) eq
    have ginv : G * G = 1 := W.chirSq
    rw [Matrix.mulVec_mulVec,ginv,Matrix.one_mulVec,Matrix.mulVec_mulVec,ginv,
      Matrix.one_mulVec] at e
    exact e
  have gw : D + star D = S + S := by
    rw [show S = star D * D from rfl,normal]
    exact gw_circle W safe
  have twice := congrArg (fun A : Op I => A *ᵥ x) gw
  rw [Matrix.add_mulVec,Matrix.add_mulVec,← same,eigen,← two_smul ℂ,← two_smul ℂ] at twice
  have act : D *ᵥ x = (r:ℂ) • x :=
    (smul_right_injective _ (by norm_num : (2:ℂ) ≠ 0)) twice
  have e : (r:ℂ) • (D *ᵥ x) = D *ᵥ x := by
    calc
      _ = star D *ᵥ (D *ᵥ x) := by rw [act,Matrix.mulVec_smul,← same,act]
      _ = _ := by rw [Matrix.mulVec_mulVec]; exact eigen.trans act.symm
  have z : ((r:ℂ) - 1) • (D *ᵥ x) = 0 := by rw [sub_smul,e,one_smul,sub_self]
  exact (smul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr (by exact_mod_cast h1.ne))

theorem gw_one (W : WilsonFrame I) (safe : Safe W.H) (t : ℝ)
    (ht : 0 < t) (h1 : t < 1) (u v : I → ℂ)
    (trial : (star v ⬝ᵥ (star W.overlap * W.overlap) *ᵥ v).re < t * (star v ⬝ᵥ v).re)
    (gap : ∀ w : I → ℂ, star u ⬝ᵥ w = 0 →
      t * (star w ⬝ᵥ w).re ≤ (star w ⬝ᵥ (star W.overlap * W.overlap) *ᵥ w).re) :
    Module.finrank ℂ W.overlap.mulVecLin.ker = 1 := by
  let D := W.overlap
  let S := star D * D
  have hs : IsSelfAdjoint S := by
    rw [isSelfAdjoint_iff,show S = star D * D from rfl,star_mul,star_star]
  obtain ⟨r,x,lt,nx,xe⟩ := spectral_trial S hs t v trial
  have dx := gw_mode_zero W safe r (lt.trans h1) x xe (low_mode_line S u t r gap lt x nx xe)
  have sx (w : I → ℂ) (hw : D *ᵥ w = 0) : S *ᵥ w = ((0:ℝ):ℂ) • w := by
    rw [show S = star D * D from rfl,← Matrix.mulVec_mulVec,hw,Matrix.mulVec_zero,
      Complex.ofReal_zero,zero_smul]
  let y : D.mulVecLin.ker := ⟨x,dx⟩
  have ntr : Nontrivial D.mulVecLin.ker := ⟨y,0,fun h => nx (congrArg Subtype.val h)⟩
  have pos : 0 < Module.finrank ℂ D.mulVecLin.ker := Module.finrank_pos_iff.mpr ntr
  have bound : Module.finrank ℂ D.mulVecLin.ker ≤ 1 := by
    refine finrank_le_one_iff.mpr ⟨y,?_⟩
    intro w
    obtain ⟨c,hc⟩ := low_mode_line S u t 0 gap ht x nx (sx x dx) w.val (sx _ w.property)
    exact ⟨c,Subtype.ext hc⟩
  exact le_antisymm bound pos

variable {N : Side}

theorem charged_gw_one (l : Label) (α : Axis → ℝ) (hn : 20 ≤ N.val)
    (t : ℝ) (ht : 0 < t) (h1 : t < 1) (u v : LineSite N → ℂ)
    (trial : (star v ⬝ᵥ (star (firstLine N l α).overlap * (firstLine N l α).overlap) *ᵥ v).re
      < t * (star v ⬝ᵥ v).re)
    (gap : ∀ w : LineSite N → ℂ, star u ⬝ᵥ w = 0 →
      t * (star w ⬝ᵥ w).re ≤
        (star w ⬝ᵥ (star (firstLine N l α).overlap * (firstLine N l α).overlap) *ᵥ w).re) :
    chargedCount N l α = 1 :=
  gw_one (firstLine N l α) ((magnetic_safe N l α hn).2.2 (0,0)) t ht h1 u v trial gap

theorem magnetic_gw_one (l : Label) (α : Axis → ℝ) (hn : 20 ≤ N.val)
    (t : ℝ) (ht : 0 < t) (h1 : t < 1) (u v : LineSite N → ℂ)
    (trial : (star v ⬝ᵥ (star (firstLine N l α).overlap * (firstLine N l α).overlap) *ᵥ v).re
      < t * (star v ⬝ᵥ v).re)
    (gap : ∀ w : LineSite N → ℂ, star u ⬝ᵥ w = 0 →
      t * (star w ⬝ᵥ w).re ≤
        (star w ⬝ᵥ (star (firstLine N l α).overlap * (firstLine N l α).overlap) *ᵥ w).re) :
    kernelDim (magnetic N l α) 0 = 2 := by
  rw [magnetic_count N l α hn,charged_gw_one l α hn t ht h1 u v trial gap,mul_one]

#print axioms spectral_trial
#print axioms mode_separation
#print axioms low_mode_line
#print axioms gw_mode_zero
#print axioms gw_one
#print axioms charged_gw_one
#print axioms magnetic_gw_one
end Actual1655.EvenFlux
