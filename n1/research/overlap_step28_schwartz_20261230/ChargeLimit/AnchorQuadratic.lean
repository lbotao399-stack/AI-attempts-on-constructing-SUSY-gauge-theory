import ChargeLimit.AnchorFrame

/-! Complex-valued affine quadratic readings of mixed bidegree. The matrix need not be Hermitian. This permits noisy inputs before imposing positivity. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Stability
open Physical GNS Ordered OneField
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {u x : Fit}

open Complex (I)

abbrev Coeff := Fin 3 → Fin 3 → ℂ

def bil (K : Coeff) (x y : Fit) := ∑ i, ∑ j, star (x i) * y j * K i j

def quad (c : ℂ) (K : Coeff) (x : Fit) := c + bil K x x

def Quadratic (F : Fit → ℂ) : Prop := ∃ (c : ℂ) (K : Coeff), F = quad c K

variable {F G : Fit → ℂ}

theorem Quadratic.const (c : ℂ) : Quadratic (fun _ => c) :=
  ⟨c,0,funext fun x => by simp [quad,bil]⟩

theorem Quadratic.add (h : Quadratic F) (g : Quadratic G) :
    Quadratic (fun x => F x + G x) := by
  obtain ⟨c,K,rfl⟩ := h
  obtain ⟨d,M,rfl⟩ := g
  refine ⟨c+d,K+M,funext fun x => ?_⟩
  simp only [quad,bil,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  abel

theorem Quadratic.sub (h : Quadratic F) (g : Quadratic G) :
    Quadratic (fun x => F x - G x) := by
  obtain ⟨c,K,rfl⟩ := h
  obtain ⟨d,M,rfl⟩ := g
  refine ⟨c-d,K-M,funext fun x => ?_⟩
  simp only [quad,bil,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
  abel

theorem Quadratic.adjoint (h : Quadratic F) : Quadratic (fun x => star (F x)) := by
  obtain ⟨c,K,rfl⟩ := h
  refine ⟨star c,fun i j => star (K j i),funext fun x => ?_⟩
  simp only [quad,bil,star_add,star_sum,star_mul',star_star]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem Quadratic.half (h : Quadratic F) : Quadratic (fun x => F x / 2) := by
  obtain ⟨c,K,rfl⟩ := h
  refine ⟨c/2,fun i j => K i j/2,funext fun x => ?_⟩
  simp only [quad,bil,add_div,Finset.sum_div,mul_div_assoc]

theorem Quadratic.real (h : Quadratic F) : Quadratic (fun x => ((F x).re:ℂ)) := by
  have he : (fun x => ((F x).re:ℂ)) = fun x => (F x + star (F x))/2 := by
    funext x
    rw [← OneField.two_re,mul_div_cancel_left₀ _ (by norm_num : (2:ℂ) ≠ 0)]
  rw [he]
  exact (h.add h.adjoint).half

lemma bil_add (K : Coeff) (x y z : Fit) :
    bil K (x+y) z = bil K x z + bil K y z ∧ bil K z (x+y) = bil K z x + bil K z y := by
  simp only [bil,Pi.add_apply,star_add,add_mul,mul_add,Finset.sum_add_distrib,and_self]

lemma bil_scale (K : Coeff) (x y : Fit) (c : ℂ) :
    bil K (c • x) y = star c * bil K x y ∧ bil K x (c • y) = c * bil K x y := by
  simp only [bil,Pi.smul_apply,smul_eq_mul,star_mul',Finset.mul_sum]
  constructor <;> refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_ <;> ring

def e (i : Fin 3) : Fit := Pi.single i 1

lemma bil_e (K : Coeff) (i j : Fin 3) : bil K (e i) (e j) = K i j := by
  simp [bil,e,Pi.single_apply,ite_mul,mul_ite]

end ChargeLimit.Stability
