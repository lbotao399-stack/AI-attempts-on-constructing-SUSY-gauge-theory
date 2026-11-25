-- SPDX-License-Identifier: Apache-2.0
import YM.Next.STATIONARY.OneLoop.Leading

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery.Stationary
open Function Filter YM YM.Lattice YM.RG YM.Exterior YM.Precision YM.Wilson YM.Bloch YM.Laurent
  YM.Stationary YM.Stationary.Audience Matrix
open scoped Topology

/-- Both link phases cancel from the mixed term of the Wilson ghost vertex. -/
theorem quarry_ghost_phase {G : Gauge} (a : Axis) (b u v : G.ColorIndex) (p k : Momentum) :
    (quarry G).spot (coord a,b) p k (vac,u) (vac,v) =
      (Exterior.q (-(k+p)) a - Exterior.q k a)*tintX b u v := by
  rw [recordStand, factor, factor]
  unfold Exterior.q
  ring

/-- The full first-order Wilson ghost vertex for arbitrary external and internal rays. -/
theorem ghostPing {G : Gauge} (a : Axis) (b u v : G.ColorIndex) (p k : Track) :
    Tendsto (fun t : ℝ => (t:ℂ)⁻¹ * (quarry G).spot (coord a,b) (axes (t • p))
      (axes (t • k)) (vac,u) (vac,v)) cutRay (𝓝 (-(2*tachy k a+tachy p a)*tintX b u v)) := by
  have path (t : ℝ) : -(axes (t • k)+axes (t • p))=axes (t • (-(k+p))) := by
    rw [smul_neg, axes_flip,smul_add,axes_solid]
  have limit := ((qPitch a (-(k+p))).sub (qPitch a k)).mul_const (tintX b u v)
  convert limit using 1
  · funext t
    rw [quarry_ghost_phase,path]
    ring
  · congr 1
    unfold tachy
    simp only [Pi.neg_apply,Pi.add_apply,Complex.ofReal_neg,Complex.ofReal_add]
    ring

theorem quarry_transverse_sine {G : Gauge} (b u v : G.ColorIndex) (k : Track) (t : ℝ) :
    (quarry G).spot (coord 1,b) (axes (t • step 0)) (axes k) (vac,u) (vac,v) =
      (-2 * Complex.I * (Real.sin (k 1):ℂ))*tintX b u v := by
  rw [quarry_ghost_phase,Complex.ofReal_sin]
  congr 1
  change (Complex.exp (Complex.I * -(↑(k 1) + ↑((t • step (0:Axis) : Track) 1))) - 1) -
    (Complex.exp (Complex.I * ↑(k 1))-1) = _
  have orth : (t • step (0:Axis) : Track) 1 = 0 := by
    simp [step]
  rw [orth,Complex.ofReal_zero,add_zero]
  rw [Complex.sin, mul_comm Complex.I (-(k 1:ℂ)), mul_comm Complex.I (k 1:ℂ)]
  linear_combination (Complex.exp (-(k 1:ℂ)*Complex.I)-Complex.exp ((k 1:ℂ)*Complex.I)) * Complex.I_mul_I

private theorem triple_scalar {ι α : Type} [Fintype α] [DecidableEq α] (F : Film ι α α)
    (b : ι) (p k : Momentum) (x y : ℂ)
    (hk : F.tab k = x • 1) (hq : F.tab (k+p) = y • 1) :
    (tripleFilm F).spot b p k = (x^2+x*y+y^2) • F.spot b p k := by
  simp only [tripleFilm,Film.pay,hk,hq,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_one,Matrix.one_mul,smul_smul,← add_smul]
  congr 1
  ring

private theorem cube_scalar {ι α : Type} [Fintype α] [DecidableEq α] (F : Film ι α α)
    (k : Momentum) (x : ℂ) (h : F.tab k=x • 1) :
    (tripleFilm F).tab k=x^3 • 1 := by
  simp only [tripleFilm,Film.pay,h,Matrix.mul_smul,Matrix.mul_one,smul_smul]
  congr 1
  ring

/-- Exact nine-factor insertion for the actual regulated ghost film at real momentum. -/
theorem coring_vertex {G : Gauge} {μ : ℝ} (hm : 0 < μ) (b : Fslot G) (p k : Momentum)
    (hk : star k=k) (hp : star p=p) :
    let x := (soda μ k)⁻¹
    let y := (soda μ (k+p))⁻¹
    (coring G μ).spot b p k =
      (1-(μ:ℂ)^20*x*y*(x^2+x*y+y^2)*(x^6+x^3*y^3+y^6)) • (quarry G).spot b p k := by
  intro x y
  let v := (μ:ℂ)^2
  have hq : star (k+p)=k+p := by rw [star_add,hk,hp]
  have inv (q : Momentum) (hr : star q=q) :
      (cinder G μ).coupon q = (soda μ q)⁻¹ • 1 := by
    rw [Film.coupon,crumbly (σ:=1) zero_lt_one q (YM.Work.F07.realStrip _ zero_lt_one hr),
      inverse_stamp _ (soda_ne hm hr)]
  have tab (q : Momentum) (hr : star q=q) :
      (chert G μ).tab q = (v*(soda μ q)⁻¹) • 1 := by
    change (↑(μ^2):ℂ) • (cinder G μ).coupon q = _
    rw [inv q hr,smul_smul,Complex.ofReal_pow]
  have spot : (chert G μ).spot b p k = (-(v*y*x)) • (quarry G).spot b p k := by
    change (↑(μ^2):ℂ) • (-((cinder G μ).coupon (k+p) * ((cinder G μ).spot b p k) *
      (cinder G μ).coupon k)) = _
    rw [inv (k+p) hq,inv k hk]
    simp only [cinder,Film.plus,Film.cardF,add_zero,
      Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,Matrix.one_mul,Complex.ofReal_pow,← neg_smul,smul_smul]
    congr 1
    dsimp [x,y,v]
    ring
  have cx := cube_scalar (chert G μ) k (v*x) (tab k hk)
  have cy := cube_scalar (chert G μ) (k+p) (v*y) (tab (k+p) hq)
  have inner := triple_scalar (chert G μ) b p k (v*x) (v*y) (tab k hk) (tab (k+p) hq)
  have outer := triple_scalar (tripleFilm (chert G μ)) b p k ((v*x)^3) ((v*y)^3) cx cy
  change (quarry G).spot b p k + (↑(μ^2):ℂ) • _ = _
  rw [outer,inner,spot,Complex.ofReal_pow,smul_smul,smul_smul,smul_smul]
  rw [← one_smul ℂ ((quarry G).spot b p k)] at ⊢
  simp only [smul_smul,← add_smul,mul_one]
  congr 1
  dsimp [v]
  ring

/-- The exact transverse numerator before closing the ghost color trace. -/
theorem coring_transverse_sine {G : Gauge} {μ : ℝ} (hm : 0 < μ) (b u v : G.ColorIndex)
    (k : Track) (t : ℝ) :
    let p := axes (t • step (0:Axis) : Track)
    let x := (soda μ (axes k))⁻¹
    let y := (soda μ (axes k+p))⁻¹
    (coring G μ).spot (coord 1,b) p (axes k) (vac,u) (vac,v) =
      (1-(μ:ℂ)^20*x*y*(x^2+x*y+y^2)*(x^6+x^3*y^3+y^6)) *
      ((-2*Complex.I*(Real.sin (k 1):ℂ))*tintX b u v) := by
  intro p x y
  rw [coring_vertex hm _ p (axes k) (axes_real _) (axes_real _),Matrix.smul_apply,
    smul_eq_mul,quarry_transverse_sine]

end OctoberRecovery.Stationary
#print axioms OctoberRecovery.Stationary.ghostPing
#print axioms OctoberRecovery.Stationary.quarry_transverse_sine
#print axioms OctoberRecovery.Stationary.coring_vertex
#print axioms OctoberRecovery.Stationary.coring_transverse_sine
