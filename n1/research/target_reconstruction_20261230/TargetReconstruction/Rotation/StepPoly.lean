import TargetReconstruction.Rotation.StepWeak

/-! # The quadratic part on a sphere -/

namespace TargetReconstruction.Rotation.Step
open Filter Topology MeasureTheory Paper Complex
noncomputable section


open scoped ContDiff

abbrev M := I4 × I4
abbrev Coeff := M → ℂ
def mono (p : M) (x : Space) : ℂ := (x p.1 : ℂ) * x p.2
def form (a : Coeff) (x : Space) : ℂ := ∑ p, mono p x * a p

lemma norm_sum (x : Space) : ∑ i, (x i : ℂ)^2 = (‖x‖ : ℂ)^2 := by
  rw [← ofReal_pow,EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs]

private lemma constant_part (a : ℂ) :
    ∃ b : Coeff, ∀ x : Space, ‖x‖ = 1 → form b x = a := by
  refine ⟨fun p => if p.1 = p.2 then a else 0, fun x hx => ?_⟩
  simp [form,Fintype.sum_prod_type,mono,← Finset.sum_mul,← sq,norm_sum,hx]

private lemma single_part (p : M) (a : ℂ) :
    ∃ b : Coeff, ∀ x : Space, ‖x‖ = 1 → form b x = mono p x * a :=
  ⟨Pi.single p a, fun _ _ => by simp [form,Pi.single_apply]⟩

private def term (d : I4 →₀ ℕ) (x : Space) := d.prod fun i n => (x i : ℂ)^n

private lemma term_add (d e : I4 →₀ ℕ) (x : Space) :
    term (d+e) x = term d x * term e x :=
  Finsupp.prod_add_index (by simp) (by simp [pow_add])

private lemma term_one (i : I4) (x : Space) :
    term (Finsupp.single i 1) x = x i := by simp [term]

private lemma piece (d : I4 →₀ ℕ) (hd : d.toMultiset.card ≤ 3) (a : ℂ) (r : ℝ) :
    ∃ b : Coeff, ∀ x : Space, ‖x‖ = 1 →
      form b x = (a * term d (r • x) + a * term d (-(r • x))) / 2 := by
  generalize he : d.toMultiset.card = n at hd
  have hm := Finsupp.toMultiset_toFinsupp d
  interval_cases n
  · rw [Multiset.card_eq_zero.mp he,Multiset.toFinsupp_zero] at hm
    obtain ⟨b,h⟩ := constant_part a
    refine ⟨b,fun x hx => ?_⟩
    rw [h x hx, ← hm]
    simp [term]
    <;> ring
  · obtain ⟨i,e⟩ := Multiset.card_eq_one.mp he
    rw [e,Multiset.toFinsupp_singleton] at hm
    refine ⟨0,fun x hx => ?_⟩
    rw [← hm,term_one,term_one]
    simp [form]
  · obtain ⟨i,j,e⟩ := Multiset.card_eq_two.mp he
    rw [e,show ({i,j} : Multiset I4) = {i} + {j} by rfl,
      Multiset.toFinsupp_add,Multiset.toFinsupp_singleton,Multiset.toFinsupp_singleton] at hm
    obtain ⟨b,h⟩ := single_part (i,j) (a*r^2)
    refine ⟨b, fun x hx => ?_⟩
    rw [h x hx, ← hm,term_add,term_add]
    simp [term_one,mono]
    <;> ring
  · obtain ⟨i,j,k,e⟩ := Multiset.card_eq_three.mp he
    rw [e,show ({i,j,k} : Multiset I4) = {i} + ({j} + {k}) by rfl] at hm
    simp only [Multiset.toFinsupp_add,Multiset.toFinsupp_singleton] at hm
    refine ⟨0,fun x hx => ?_⟩
    rw [← hm]
    simp [form,term_add,term_one]
    <;> ring

lemma even_form (p : MvPolynomial I4 ℂ) (hp : p.totalDegree ≤ 3) (r : ℝ) :
    ∃ b : Coeff, ∀ x : Space, ‖x‖ = 1 → form b x =
      (at' p (fun i => (r • x) i) + at' p (fun i => (-(r • x)) i)) / 2 := by
  rw [MvPolynomial.totalDegree_eq] at hp
  have H (d) (hd : d ∈ p.support) := piece d ((Finset.le_sup hd).trans hp)
    (MvPolynomial.coeff d p) r
  choose! b hb using H
  refine ⟨∑ d ∈ p.support, b d,fun x hx => ?_⟩
  have e (z : Space) : at' p (fun i => z i) =
      ∑ d ∈ p.support, MvPolynomial.coeff d p * term d z := by
    unfold at'
    conv_lhs => rw [p.as_sum]
    simp only [map_sum,MvPolynomial.eval_monomial,term]
  rw [e,e,← Finset.sum_add_distrib, Finset.sum_div]
  simp only [form,Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun d hd => hb d hd x hx

def rot (a b : I4) := moved (quarterTurn a b)
def sign (b i : I4) : ℂ := if i = b then -1 else 1

lemma rot_at {a b : I4} (hab : a ≠ b) (x : Space) (i : I4) :
    rot a b x i = (if i = a then -1 else 1) * x (Equiv.swap a b i) := by
  have e (j : I4) : quarterTurn a b i j =
      if j = Equiv.swap a b i then (if i = a then -1 else 1) else 0 := by
    unfold quarterTurn
    rw [Equiv.swap_apply_def]
    split_ifs <;> first | rfl | grind
  simp [rot,moved,Matrix.mulVec,dotProduct,e,ite_mul]

lemma rot_norm {a b : I4} (hab : a ≠ b) (x : Space) : ‖rot a b x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.swap a b) (fun i => ‖x i‖^2))
  apply Finset.sum_congr rfl
  intro i _
  rw [rot_at hab]
  split <;> simp

lemma rot_ne {a b : I4} (hab : a ≠ b) {x : Space} (hx : x ≠ 0) : rot a b x ≠ 0 :=
  norm_ne_zero_iff.mp ((rot_norm hab _).symm ▸ norm_ne_zero_iff.mpr hx)

variable {K : Tensor}

lemma turn (h : StressPair K) {a b : I4} (hab : a ≠ b) (i j k l : I4)
    {x : Space} (hx : x ≠ 0) :
    K i j k l x = sign b i * sign b j * sign b k * sign b l *
      K (Equiv.swap a b i) (Equiv.swap a b j) (Equiv.swap a b k) (Equiv.swap a b l) (rot a b x) := by
  have e (u v : I4) : (quarterTurn a b u v : ℂ) =
      if u = Equiv.swap a b v then sign b v else 0 := by
    unfold quarterTurn sign
    rw [Equiv.swap_apply_def]
    split_ifs <;> simp <;> grind
  rw [h.turn _ _ hab i j k l x hx]
  simp [ofReal_mul,e,ite_mul,mul_ite,rot]

private def flip2 (a b i : I4) := sign b i * sign b (Equiv.swap a b i)

private lemma twice (h : StressPair K) {a b : I4} (hab : a ≠ b) (i j k l : I4)
    {x : Space} (hx : x ≠ 0) :
    K i j k l x = flip2 a b i * flip2 a b j * flip2 a b k * flip2 a b l *
      K i j k l (rot a b (rot a b x)) := by
  rw [turn h hab _ _ _ _ hx, turn h hab _ _ _ _ (rot_ne hab hx)]
  simp only [Equiv.swap_apply_self,flip2]
  ring

lemma evenK (h : StressPair K) (i j k l : I4) {x : Space} (hx : x ≠ 0) :
    K i j k l x = K i j k l (-x) := by
  have a : (0 : I4) ≠ 1 := by decide
  have b : (2 : I4) ≠ 3 := by decide
  have s (m : I4) : flip2 0 1 m * flip2 2 3 m = -1 := by
    fin_cases m <;> norm_num [flip2, sign,Equiv.swap_apply_def, I4, Fin.ext_iff]
  have r : rot 2 3 (rot 2 3 (rot 0 1 (rot 0 1 x))) = -x := by
    ext m
    simp only [rot_at a, rot_at b,Equiv.swap_apply_self, PiLp.neg_apply]
    fin_cases m <;> norm_num [Equiv.swap_apply_def, I4, Fin.ext_iff]
  rw [twice h a _ _ _ _ hx, twice h b _ _ _ _ (rot_ne a (rot_ne a hx)),r]
  calc
    _ = (flip2 0 1 i * flip2 2 3 i) * (flip2 0 1 j * flip2 2 3 j) *
        (flip2 0 1 k * flip2 2 3 k) * (flip2 0 1 l * flip2 2 3 l) * K i j k l (-x) := by ring
    _ = _ := by simp [s]
