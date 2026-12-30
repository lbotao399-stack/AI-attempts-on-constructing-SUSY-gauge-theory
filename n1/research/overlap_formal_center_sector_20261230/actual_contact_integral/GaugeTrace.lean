import GaugeContact

/-! Ordered one-pair polar trace on the actual spin/color slots.
At rank loss the zero branch remains explicit. -/
set_option autoImplicit false
noncomputable section
open Finset Actual1655 Contact1655
open scoped Matrix
namespace Gauge1655
variable {n : ℕ}

def loc (i : Slots n) : Fin n := ⟨i.val / 12, by omega⟩

def coordinates (n : ℕ) : (Fin n × Fin 3 × Fin 4) ≃ Slots n where
  toFun t := ⟨12*t.1.val + 3*t.2.2.val + t.2.1.val, by omega⟩
  invFun i := (loc i,colorOf i,spinOf i)
  left_inv := by rintro ⟨a,b,c⟩; simp only [loc,spinOf,colorOf,Prod.mk.injEq,Fin.ext_iff]; omega
  right_inv i := by simp only [loc,spinOf,colorOf,Fin.ext_iff]; omega

theorem sumFlat (f : Slots n → ℂ) :
    ∑ i, f i = ∑ x, ∑ c, ∑ s, f (coordinates n (x,c,s)) := by
  rw [← (coordinates n).sum_comp f]
  simp only [Fintype.sum_prod_type]

theorem inverseEntry (x y : Fin n) (c d : Fin 3) (s t : Fin 4) :
    (-blockCharge false n) (coordinates n (x,c,s)) (coordinates n (y,d,t)) =
      if x = y then (if c = d then -spinCharge s.val t.val else 0) else 0 := by
  have z (a : Fin n) (b : Fin 3) (r : Fin 4) :
      loc (coordinates n (a,b,r)) = a ∧ colorOf (coordinates n (a,b,r)) = b ∧
        spinOf (coordinates n (a,b,r)) = r := by
    simp only [coordinates,Equiv.coe_fn_mk,loc,colorOf,spinOf,Fin.ext_iff]; omega
  change -(if (loc (coordinates n (x,c,s))).val = (loc (coordinates n (y,d,t))).val then
      spinCharge (spinOf (coordinates n (x,c,s))).val (spinOf (coordinates n (y,d,t))).val *
        colorCharge false (colorOf (coordinates n (x,c,s))).val
          (colorOf (coordinates n (y,d,t))).val else 0) = _
  rw [(z x c s).1,(z y d t).1,(z x c s).2.1,(z y d t).2.1,(z x c s).2.2,(z y d t).2.2]
  simp [colorCharge,Fin.ext_iff,neg_ite,mul_ite]

abbrev Spinor (n : ℕ) := Fin n → Fin 4 → ℂ
abbrev ColourRow (n : ℕ) := Fin n → Fin 3 → ℂ
def tensor (a : ℂ) (f : Spinor n) (h : ColourRow n) (i : Slots n) :=
  a^2 * f (loc i) (spinOf i) * h (loc i) (colorOf i)
def bilinear (f g : Spinor n) (x : Fin n) : ℂ :=
  ∑ t, ∑ s, f x s * (-spinCharge s.val t.val) * g x t

theorem tensorEntry (a : ℂ) (f : Spinor n) (h : ColourRow n) (x : Fin n) (c : Fin 3)
    (s : Fin 4) :
    tensor a f h (coordinates n (x,c,s)) = a^2 * f x s * h x c := by
  have h1 := (coordinates n).symm_apply_apply (x,c,s)
  change (loc _,colorOf _,spinOf _) = _ at h1
  simp only [Prod.mk.injEq] at h1
  rw [tensor,h1.1,h1.2.1,h1.2.2]

theorem dualEntry (a : ℂ) (f : Spinor n) (h : ColourRow n) (x : Fin n) (c : Fin 3)
    (t : Fin 4) :
    row (tensor a f h) (-blockCharge false n) (coordinates n (x,c,t)) =
      ∑ s, a^2 * f x s * h x c * (-spinCharge s.val t.val) := by
  rw [row,sumFlat]
  simp only [inverseEntry,tensorEntry]
  rw [sum_eq_single_of_mem x (mem_univ _)]
  · rw [sum_eq_single_of_mem c (mem_univ _)]
    · simp
    · intro d _ hd
      simp [hd]
  · intro y _ hy
    simp [hy]

theorem mixedTensor (a : ℂ) (f g : Spinor n) (h j : ColourRow n) :
    Contact1655.minor (dualRows (-blockCharge false n) 1 [tensor a f h]) [tensor a g j] =
      ∑ x, a^4 * bilinear f g x * ∑ c, h x c * j x c := by
  simp [Contact1655.minor,dualRows,lastDet,alt]
  rw [Contact1655.prod,sumFlat]
  simp only [dualEntry,tensorEntry,bilinear,Finset.mul_sum,Finset.sum_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => by ring

theorem sixPolar (a : ℂ) (f g : Spinor n) (P : Fin 6 → ColourRow n)
    (tr : ∀ x, ∑ c, ∑ p, P p x c * P p x c = 3) :
    ∑ p, Contact1655.minor
      (dualRows (-blockCharge false n) 1 [tensor a f (P p)]) [tensor a g (P p)] =
      3 * a^4 * ∑ x, bilinear f g x := by
  simp only [mixedTensor]
  rw [sum_comm,Finset.mul_sum]
  exact sum_congr rfl fun x _ => by
    rw [← Finset.mul_sum,sum_comm,tr]
    ring

theorem sixVariable (a : ℂ) (f g : Spinor n) (P : Fin 6 → ColourRow n) (weight : Fin n → ℂ)
    (tr : ∀ x, ∑ c, ∑ p, P p x c * P p x c = weight x) :
    ∑ p, Contact1655.minor
      (dualRows (-blockCharge false n) 1 [tensor a f (P p)]) [tensor a g (P p)] =
      ∑ x, a^4 * bilinear f g x * weight x := by
  simp only [mixedTensor]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => by rw [← Finset.mul_sum,sum_comm,tr]

theorem varyingSum {Ω I R : Type} {G : IntGood Ω} [Fintype I] [LinearOrder I]
    (d : Data G I R) (e : Frame I) (u v : ℂ) (uv : u*v = 1) (w : Ω → ℂ)
    (r s : Fin 6 → R) (z : Ω → ℂ) (P : Fin 6 → Polynomial ℂ)
    (law : ∀ p, Law d e u v [r p] [s p] w (P p))
    (h : ∀ x, ∑ p, minorAt d [r p] [s p] x = z x) (k : ℕ) :
    let q := fun x => w x * (z x * (ordP e (d.C * d.D x) d.C []).coeff k)
    G.good q ∧ (∑ p, P p).coeff k = G.integrate q := by
  let f := fun p x => w x *
    (minorAt d [r p] [s p] x * (ordP e (d.C * d.D x) d.C []).coeff k)
  have good (p) : G.good (f p) := ((law p).balanced uv rfl k).1
  have each (p) : (P p).coeff k = G.integrate (f p) := ((law p).balanced uv rfl k).2
  have zsum (x) : ∑ p, f p x = w x * (z x * (ordP e (d.C * d.D x) d.C []).coeff k) := by
    simp only [f,← Finset.mul_sum,← Finset.sum_mul,h]
  have a := goodSum G univ f (fun p _ => good p)
  have t := intSum G univ f (fun p _ => good p)
  simp only [zsum] at a t
  exact ⟨a, by simpa only [Polynomial.finsetSum_coeff,each] using t.symm⟩

end Gauge1655
