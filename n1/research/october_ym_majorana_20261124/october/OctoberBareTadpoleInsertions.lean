-- SPDX-License-Identifier: Apache-2.0
import YM.Next.STATIONARY.OneLoop.Leading

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery.Stationary
open Function YM YM.Lattice YM.RG YM.Exterior YM.Precision YM.Wilson YM.Bloch YM.Laurent
  YM.Stationary YM.Stationary.Audience Matrix

/-- Opposite external momenta cancel from the unregulated two-field ghost vertex.
    Both orders of the single-insertion product are retained. -/
theorem quarry_arch_opposite {G : Gauge} (b c : Fslot G) (p k : Momentum) :
    (quarry G).arch b c (-p) p k = (quarry G).arch b c 0 0 k := by
  have one (a : Fslot G) (q k : Momentum) : (matina G).spot a q k=(matina G).spot a 0 k := by
    simp only [matina,Film.plus,Film.pay,firstRay,boardF,Film.cardF,Pi.zero_apply,
      Matrix.mul_zero,add_zero,zero_add]
    rfl
  have two (a d : Fslot G) (q q' k : Momentum) :
      (matina G).arch a d q q' k=(matina G).arch a d 0 0 k := by
    simp only [matina,Film.plus,Film.pay,firstRay,boardF,Film.cardF,Pi.zero_apply,
      Matrix.mul_zero,add_zero,zero_add]
    rfl
  have plus : k+p+-p=k := by abel
  have minus : k+-p+p=k := by abel
  simp only [quarry,Film.pay,Film.rear,neg_add_cancel,add_zero,plus,minus]
  rw [one c p (-k),one b (-p) k,one b (-p) (-k),one c p k,two b c (-p) p k,two b c (-p) p (-k)]

private theorem triple_tab {ι α : Type} [Fintype α] [DecidableEq α] (F : Film ι α α)
    (k : Momentum) (x : ℂ) (h : F.tab k=x • 1) :
    (tripleFilm F).tab k=x^3 • 1 := by
  simp only [tripleFilm,Film.pay,h,Matrix.mul_smul,Matrix.mul_one,smul_smul]
  congr 1
  ring

private theorem triple_spot {ι α : Type} [Fintype α] [DecidableEq α] (F : Film ι α α)
    (b : ι) (p k : Momentum) (x y : ℂ) (hk : F.tab k=x • 1) (hp : F.tab (k+p)=y • 1) :
    (tripleFilm F).spot b p k=(x^2+x*y+y^2) • F.spot b p k := by
  simp only [tripleFilm,Film.pay,hk,hp,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_one,Matrix.one_mul,smul_smul,← add_smul]
  congr 1
  ring

private theorem triple_arch {ι α : Type} [Fintype α] [DecidableEq α] (F : Film ι α α)
    (b c : ι) (p k : Momentum) (x y z : ℂ)
    (hk : F.tab k=x • 1) (hp : F.tab (k+p)=y • 1) (hm : F.tab (k+-p)=z • 1) :
    (tripleFilm F).arch b c (-p) p k =
      (3*x^2) • F.arch b c (-p) p k +
      (2*x+y) • (F.spot b (-p) (k+p)*F.spot c p k) +
      (2*x+z) • (F.spot c p (k+-p)*F.spot b (-p) k) := by
  have pl : k+-p+p=k := by abel
  have mi : k+p+-p=k := by abel
  simp only [tripleFilm,Film.pay,neg_add_cancel,add_zero,pl,mi,hk,hp,hm,
    Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_one,
    smul_smul]
  ext i j
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  ring

/-- Nine ordered factors give the two distinct matrix products with their respective
    intermediate scalar symbols. At equal nodes each coefficient is 36 x^7. -/
theorem ninth_film_arch {ι α : Type} [Fintype α] [DecidableEq α] (F : Film ι α α)
    (b c : ι) (p k : Momentum) (x y z : ℂ)
    (hk : F.tab k=x • 1) (hp : F.tab (k+p)=y • 1) (hm : F.tab (k+-p)=z • 1) :
    let coeff (a : ℂ) := 8*x^7+7*x^6*a+6*x^5*a^2+5*x^4*a^3+
      4*x^3*a^4+3*x^2*a^5+2*x*a^6+a^7
    (tripleFilm (tripleFilm F)).arch b c (-p) p k =
      (9*x^8) • F.arch b c (-p) p k +
      coeff y • (F.spot b (-p) (k+p)*F.spot c p k) +
      coeff z • (F.spot c p (k+-p)*F.spot b (-p) k) := by
  intro coeff
  have plus : k+p+-p=k := by abel
  have minus : k+-p+p=k := by abel
  have outer := triple_arch (tripleFilm F) b c p k (x^3) (y^3) (z^3)
    (triple_tab F _ x hk) (triple_tab F _ y hp) (triple_tab F _ z hm)
  rw [outer,triple_arch F b c p k x y z hk hp hm,
      triple_spot F b (-p) (k+p) y x hp (by rw [plus]; exact hk),
      triple_spot F c p k x y hk hp,
      triple_spot F c p (k+-p) z x hm (by rw [minus]; exact hk),
      triple_spot F b (-p) k x z hk hm]
  simp only [Matrix.mul_smul,Matrix.smul_mul,smul_add,smul_smul]
  ext i j
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,coeff]
  ring

/-- The two-leg insertion in the actual ninth inverse-power ghost regulator; the
    exponents and the two ordered ghost products are retained at coincident nodes. -/
theorem chisel_two_insertions {G : Gauge} (b c : Fslot G) (p k : Momentum)
    (μ : ℝ) (mass : 0<μ) (hp : star p=p) (hk : star k=k) :
    let x := (soda μ k)⁻¹
    let y := (soda μ (k+p))⁻¹
    let z := (soda μ (k+-p))⁻¹
    let coeff (v : ℂ) := (μ:ℂ)^20*(9*x^10*v+8*x^9*v^2+7*x^8*v^3+6*x^7*v^4+
      5*x^6*v^5+4*x^5*v^6+3*x^4*v^7+2*x^3*v^8+x^2*v^9)
    let F := quarry G
    (chisel G μ).arch b c (-p) p k =
      (-9*(μ:ℂ)^20*x^10) • F.arch b c (-p) p k +
      coeff y • (F.spot b (-p) (k+p)*F.spot c p k) +
      coeff z • (F.spot c p (k+-p)*F.spot b (-p) k) := by
  intro x y z coeff F
  let v : ℂ := (μ:ℂ)^2
  have plus : k+p+-p=k := by abel
  have minus : k+-p+p=k := by abel
  have pos : star (k+p)=k+p := by rw [star_add,hk,hp]
  have neg : star (k+-p)=k+-p := by rw [star_add,star_neg,hk,hp]
  have inv (q : Momentum) (hq : star q=q) :
      (cinder G μ).coupon q=(soda μ q)⁻¹ • 1 := by
    rw [Film.coupon,crumbly (σ:=1) zero_lt_one q (YM.Work.F07.realStrip _ zero_lt_one hq),
      inverse_stamp _ (soda_ne mass hq)]
  have tab (q : Momentum) (hq : star q=q) :
      (chert G μ).tab q=(v*(soda μ q)⁻¹) • 1 := by
    change (↑(μ^2):ℂ) • (cinder G μ).coupon q=_
    rw [inv q hq,smul_smul,Complex.ofReal_pow]
  have first (a : Fslot G) (h q : Momentum) (hs : star q=q) (ht : star (q+h)=q+h) :
      (cinder G μ).vSpot a h q = (-((soda μ (q+h))⁻¹*(soda μ q)⁻¹)) • F.spot a h q := by
    rw [Film.vSpot,inv q hs,inv (q+h) ht]
    simp only [cinder,Film.plus,Film.cardF,add_zero,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.one_mul,Matrix.mul_one,smul_smul,← neg_smul,F]
    congr 1
    ring
  have A := first b (-p) (k+p) pos (by rw [plus]; exact hk)
  have B := first c p k hk pos
  have C := first c p (k+-p) neg (by rw [minus]; exact hk)
  have D := first b (-p) k hk neg
  rw [plus] at A
  rw [minus] at C
  change (cinder G μ).vSpot b (-p) (k+p) = (-(x*y)) • _ at A
  change (cinder G μ).vSpot c p k = (-(y*x)) • _ at B
  change (cinder G μ).vSpot c p (k+-p) = (-(x*z)) • _ at C
  change (cinder G μ).vSpot b (-p) k = (-(z*x)) • _ at D
  have two : (chert G μ).arch b c (-p) p k =
      (-(v*x^2)) • F.arch b c (-p) p k +
      (v*x^2*y) • (F.spot b (-p) (k+p)*F.spot c p k) +
      (v*x^2*z) • (F.spot c p (k+-p)*F.spot b (-p) k) := by
    change (↑(μ^2):ℂ) • (-(((cinder G μ).vSpot c p (k+-p)*(cinder G μ).spot b (-p) k +
      (cinder G μ).vSpot b (-p) (k+p)*(cinder G μ).spot c p k +
      (cinder G μ).coupon (k+(-p+p))*(cinder G μ).arch b c (-p) p k)*(cinder G μ).coupon k)) = _
    rw [neg_add_cancel,add_zero,inv k hk,A,C,Complex.ofReal_pow]
    simp only [cinder,Film.plus,Film.cardF,add_zero,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,
      Matrix.one_mul,smul_add,smul_smul]
    ext i j
    simp only [Matrix.neg_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,F,v,x]
    ring
  have nine := ninth_film_arch (chert G μ) b c p k (v*x) (v*y) (v*z) (tab k hk) (tab (k+p) pos) (tab (k+-p) neg)
  change (↑(μ^2):ℂ) • (tripleFilm (tripleFilm (chert G μ))).arch b c (-p) p k=_
  rw [nine,two,Complex.ofReal_pow]
  simp only [chert,Film.weight,Film.back,Pi.smul_apply,A,B,C,D,Complex.ofReal_pow,
    Matrix.mul_smul,Matrix.smul_mul,smul_add,smul_smul]
  ext i j
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,v,coeff]
  ring

end OctoberRecovery.Stationary
#print axioms OctoberRecovery.Stationary.ninth_film_arch
#print axioms OctoberRecovery.Stationary.chisel_two_insertions
#print axioms OctoberRecovery.Stationary.quarry_arch_opposite
