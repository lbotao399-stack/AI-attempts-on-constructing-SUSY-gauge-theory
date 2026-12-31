import TargetReconstruction.Statements.AuxiliarySplit
import Paper.Charge

namespace TargetReconstruction.Step05.HeatBlocks
open Paper Matrix CliffordAlgebra
open scoped ComplexConjugate
noncomputable section
set_option linter.unusedSectionVars false
variable {n ι E : Type} [Fintype n] [DecidableEq n]

abbrev Op (n : Type) := Grass n →ₗ[ℂ] Grass n
abbrev J (x : Grass n) : Grass n := involute x

lemma jj (x : Grass n) : J (J x) = x := involute_involutive x
lemma jg (p : n) : J (gen p) = -gen p := involute_ι _
lemma d1 (p : n) : leftDeriv p 1 = 0 := contractLeft_one ..
lemma dg (p q : n) (x : Grass n) :
    leftDeriv p (gen q * x) = (if p=q then x else 0) - gen q * leftDeriv p x := by
  refine (contractLeft_ι_mul (Q := (0 : QuadraticForm ℂ (n → ℂ)))
    (LinearMap.proj p) (Pi.single q 1) x).trans ?_
  change (Pi.single q (1:ℂ) : n → ℂ) p • x - _ = _
  by_cases h : p=q
  · subst q; simp only [Pi.single_eq_same, one_smul, if_true]; rfl
  · simp only [Pi.single_eq_of_ne h, zero_smul, if_neg h]; rfl

lemma swap (p : n) (x : Grass n) : gen p * x = J x * gen p := by
  induction x using grass_induction with
  | one => simp [J]
  | add x y a b => simp only [J, map_add, mul_add, add_mul, a, b]
  | smul c x a => rw [mul_smul_comm, a, ← smul_mul_assoc, J, J, map_smul]
  | mul x q h =>
    rw [← mul_assoc, h, mul_assoc, gen_swap p q]
    simp only [J, map_mul, show involute (gen q) = -gen q from jg q, mul_neg, neg_mul, mul_assoc]

/-- The product rule for a left contraction. -/
lemma prod (p : n) (x y : Grass n) :
    leftDeriv p (x*y) = leftDeriv p x * y + J x * leftDeriv p y := by
  induction x using grass_induction generalizing y with
  | one => simp [d1,J]
  | add x z a b =>
    simp only [J, add_mul, map_add, a, b]; abel
  | smul c x a => simp only [J, smul_mul_assoc, map_smul, a, smul_add]
  | mul x q h =>
    have e : leftDeriv p (gen q) = if p=q then 1 else 0 := by simpa [d1] using dg p q 1
    rw [mul_assoc, h, h, dg, e]
    split_ifs <;> simp only [J, map_mul, show involute (gen q) = -gen q from jg q,
      mul_neg, neg_mul, add_mul, mul_sub, mul_assoc, mul_zero, mul_one, zero_mul] <;> abel

lemma jd (p : n) (x : Grass n) : J (leftDeriv p x) = -leftDeriv p (J x) := by
  induction x using grass_induction with
  | one => simp [J,d1]
  | add x y a b => simp only [J,map_add,a,b,neg_add]
  | smul c x a => simp only [J,map_smul,a,smul_neg]
  | mul x q h =>
    have e : leftDeriv p (gen q) = if p=q then 1 else 0 := by simpa [d1] using dg p q 1
    unfold J at *
    rw [prod, map_add, map_mul, h, show involute (gen q) = -gen q from jg q,
      map_mul, map_mul, show involute (gen q) = -gen q from jg q, mul_neg, neg_mul, neg_neg, mul_neg, map_neg, prod, e]
    split_ifs <;> simp [J, show ∀ z : Grass n, involute (involute z) = z from jj]

def half (P : n → Prop) := Algebra.adjoin ℂ (gen '' {p | P p} : Set (Grass n))

structure Reflection (P : n → Prop) (θ : Grass n → Grass n) (m : n → n) (ε : n → ℂ) : Prop where
  inv : Function.Involutive m
  side : ∀ p, P (m p) ↔ ¬ P p
  sq : ∀ p, ε p * ε p = 1
  add : ∀ x y, θ (x+y) = θ x + θ y
  smul : ∀ (z : ℂ) x, θ (z • x) = conj z • θ x
  one : θ 1 = 1
  mul : ∀ x y, θ (x*y) = θ y * θ x
  g : ∀ p, θ (gen p) = ε p • gen (m p)

variable {P : n → Prop} {θ : Grass n → Grass n} {m : n → n} {ε : n → ℂ}
variable (h : Reflection P θ m ε)
include h

lemma tz : θ 0 = 0 := by simpa using h.smul 0 0
lemma tn (x : Grass n) : θ (-x) = -θ x := by simpa using h.smul (-1) x
lemma tsum [Fintype E] (f : E → Grass n) : θ (∑ e, f e) = ∑ e, θ (f e) :=
  map_sum (show Grass n →+ Grass n from ⟨⟨θ, tz h⟩, h.add⟩) f _

lemma jt (x : Grass n) : J (θ x) = θ (J x) := by
  induction x using grass_induction with
  | one => simp [J,h.one]
  | add x y a b => simp only [J,h.add,map_add,a,b]
  | smul c x a => simp only [J,h.smul,map_smul,a]
  | mul x p a =>
    unfold J at *
    rw [h.mul, map_mul, map_mul, h.mul, a, show involute (gen p) = -gen p from jg p,
      tn h, h.g, map_smul, show involute (gen (m p)) = -gen (m p) from jg _, smul_neg]

lemma dt (p : n) (x : Grass n) :
    leftDeriv (m p) (θ x) = ε p • θ (J (leftDeriv p x)) := by
  induction x using grass_induction with
  | one => simp [J,h.one,d1,tz h]
  | add x y a b => simp only [h.add,J,map_add,a,b,smul_add]
  | smul c x a => simp only [h.smul,J,map_smul,a]; rw [smul_comm]
  | mul x q a =>
    have e : leftDeriv p (gen q) = if p=q then 1 else 0 := by simpa [d1] using dg p q 1
    rw [h.mul,h.g,smul_mul_assoc,map_smul,dg,a,prod,e]
    simp only [h.inv.injective.eq_iff]
    by_cases k : p = q
    · subst q
      simp only [if_true, mul_one, J, map_add, map_mul, show involute (gen p) = -gen p from jg _,
        h.add,h.mul,h.g,tn h,show ∀ z : Grass n, involute (involute z) = z from jj,smul_mul_assoc,mul_smul_comm,neg_mul,smul_add,smul_sub,smul_neg]
      abel
    · simp only [if_neg k,mul_zero,add_zero,J,map_mul,show involute (gen q) = -gen q from jg _,
        h.mul,h.g,tn h,neg_mul,zero_sub,smul_neg,smul_mul_assoc,mul_smul_comm]
      rw [smul_comm]


lemma support (p : n) (hp : P p) (x : Grass n) (hx : x ∈ half P) :
    J x ∈ half P ∧ leftDeriv p x ∈ half P ∧ leftDeriv (m p) x = 0 := by
  induction hx using Algebra.adjoin_induction with
  | mem _ hx =>
    obtain ⟨q,hq,rfl⟩ := hx
    have hn : m p ≠ q := fun e => (h.side p).mp (e.symm ▸ (show P q from hq)) hp
    have e (r : n) : leftDeriv r (gen q) = if r=q then 1 else 0 := by simpa [d1] using dg r q 1
    rw [jg,e,e,if_neg hn]
    exact ⟨neg_mem (Algebra.subset_adjoin ⟨q,hq,rfl⟩), by split <;> simp, rfl⟩
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one]
    simp [J,d1,Subalgebra.smul_mem]
  | add a b _ _ u v =>
    simp only [J,map_add,u.2.2,v.2.2,add_zero]
    exact ⟨add_mem u.1 v.1,add_mem u.2.1 v.2.1,trivial⟩
  | mul a b ha hb u v =>
    rw [prod,prod,u.2.2,v.2.2,zero_mul,mul_zero,add_zero,J,map_mul]
    exact ⟨mul_mem u.1 v.1,add_mem (mul_mem u.2.1 hb) (mul_mem u.1 v.2.1),rfl⟩

omit h
def op (p : n) (b : Bool) : Op n := if b then leftDeriv p else LinearMap.mulLeft ℂ (gen p)
def sg (z : ℂ) (b : Bool) := if b then -z else z

lemma jo (p : n) (b : Bool) (x : Grass n) : J (op p b x) = -op p b (J x) := by
  cases b
  · change J (gen p * x) = - (gen p * J x)
    rw [J,map_mul,show involute (gen p) = -gen p from jg _,neg_mul]
  · exact jd p x

include h
lemma om (p : n) (hp : P p) (b : Bool) (x : Grass n) (hx : x ∈ half P) :
    op p b x ∈ half P := by
  cases b
  · exact mul_mem (Algebra.subset_adjoin ⟨p,hp,rfl⟩ : gen p ∈ half P) hx
  · exact (support h p hp x hx).2.1

lemma past (p : n) (hp : P p) (b : Bool) (x y : Grass n) (hx : x ∈ half P) :
    op p b (θ x * y) = θ (J x) * op p b y := by
  rw [← jt h]
  cases b
  · change gen p * (θ x * y) = _ * (gen p * y)
    rw [← mul_assoc,swap,mul_assoc]
  · have e := dt h (m p) x
    rw [h.inv p, (support h p hp x hx).2.2,J,map_zero,tz h,smul_zero] at e
    change leftDeriv p _ = _
    rw [prod,e,zero_mul,zero_add]; rfl

lemma future (p : n) (hp : P p) (b : Bool) (x y : Grass n) (hy : y ∈ half P) :
    op (m p) b (θ x * y) = sg (ε p) b • (θ (op p b (J x)) * y) := by
  cases b
  · change gen (m p) * (θ x * y) = ε p • (θ (gen p * J x) * y)
    rw [h.mul,h.g,← jt h,mul_smul_comm,← swap,smul_mul_assoc,smul_smul,h.sq,one_smul,mul_assoc]
  · change leftDeriv (m p) _ = -ε p • (θ (leftDeriv p (J x)) * y)
    rw [prod,(support h p hp y hy).2.2,mul_zero,add_zero,dt h,jd,tn h,smul_neg,neg_mul,
      neg_smul,smul_mul_assoc]


omit h
abbrev T (P : n → Prop) := Subtype P × Bool
abbrev kind (p : n × Bool) := op p.1 p.2
abbrev pos (p : T P) : n × Bool := (p.1.val,p.2)
abbrev negIdx (m : n → n) (p : T P) : n × Bool := (m p.1.val,p.2)
abbrev sign (ε : n → ℂ) (p : T P) := sg (ε p.1.val) p.2
abbrev K (n : Type) := n × Bool → n × Bool → ℂ

def kernel (C W : Matrix n n ℂ) : K n := fun p q =>
  if p.2 then (if q.2 then -(1/2:ℂ) * (star W * C) p.1 q.1 else 0)
  else if q.2 then -(1/2:ℂ) * (C * star W * C) p.1 q.1
  else (1/8:ℂ) * (C * (W - star W)) p.1 q.1

lemma expand (C W : Matrix n n ℂ) (x : Grass n) :
    heat C W x = (∑ p, ∑ q, kernel C W p q • kind p (kind q x)) + (-trace W/4) • x := by
  have b (f : n × Bool → Grass n) : (∑ p, f p) = ∑ p, (f (p,true) + f (p,false)) := by
    simp [Fintype.sum_prod_type]
  rw [b]
  simp only [b,heat,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.sum_apply,
    LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.id_apply,LinearMap.mulLeft_apply,
    kernel,kind,op,if_true,Bool.false_eq_true,if_false,zero_smul,add_zero,
    Paper.form,Matrix.smul_apply,smul_eq_mul,Finset.sum_mul,smul_mul_assoc,mul_assoc,
    Finset.smul_sum,smul_smul,Finset.sum_add_distrib]
  simp only [← mul_assoc (1/2:ℂ) (1/4:ℂ),show (1/2:ℂ)*(1/4)=1/8 by norm_num, neg_div,neg_smul]
  abel

variable [DecidablePred P]
include h
lemma halves (f : n × Bool → Grass n) :
    (∑ p, f p) = (∑ p : T P, f (pos p)) + ∑ p : T P, f (negIdx m p) := by
  let e : Subtype P ≃ {p // ¬ P p} :=
    ⟨fun a => ⟨m a,fun hq => (h.side _).mp hq a.property⟩,
     fun a => ⟨m a,(h.side _).mpr a.property⟩,
     fun a => Subtype.ext (h.inv a), fun a => Subtype.ext (h.inv a)⟩
  rw [Fintype.sum_prod_type, ← Fintype.sum_subtype_add_sum_subtype P,
    Fintype.sum_prod_type,Fintype.sum_prod_type,← e.sum_comp]
  rfl

lemma four (f : n × Bool → n × Bool → Grass n) :
    (∑ p, ∑ q, f p q) = ∑ p : T P, ∑ q : T P,
      (f (pos p) (pos q) + f (negIdx m p) (negIdx m q) +
       (f (negIdx m p) (pos q) + f (pos q) (negIdx m p))) := by
  rw [halves h]
  simp only [halves h,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun p q : T P => f (pos q) (negIdx m p))]
  abel

omit h
def stable (A : Subalgebra ℂ (Grass n)) (s : ℤˣ) : Submodule ℂ (Grass n) where
  carrier := {x | x ∈ A ∧ OfParity s x}
  zero_mem' := ⟨A.zero_mem, by simp [OfParity]⟩
  add_mem' := by
    rintro x y ⟨a,u⟩ ⟨b,v⟩
    exact ⟨add_mem a b, by unfold OfParity at *; rw [map_add,u,v,smul_add]⟩
  smul_mem' := by
    rintro c x ⟨a,u⟩
    exact ⟨A.smul_mem a c, by unfold OfParity at *; rw [map_smul,u,smul_comm]⟩

include h
lemma odd (p : T P) {s : ℤˣ} {x : Grass n} (hx : x ∈ stable (half P) s) :
    kind (pos p) x ∈ stable (half P) (-s) := by
  refine ⟨om h _ p.1.property _ _ hx.1, ?_⟩
  change J (op _ _ x) = _
  rw [jo,show J x = _ from hx.2,map_smul]
  simp [kind]

lemma actions (p q : T P) (x y : Grass n) (hx : x ∈ half P) (hy : y ∈ half P) :
    let a := kind (pos p)
    let b := kind (pos q)
    let u := kind (negIdx m p)
    let v := kind (negIdx m q)
    let z := θ x * y
    a (b z) = θ x * a (b y) ∧
    u (v z) = -(sign ε p * sign ε q) • (θ (a (b x)) * y) ∧
    u (b z) = sign ε p • (θ (a x) * b y) ∧
    b (u z) = -sign ε p • (θ (a x) * b y) := by
  dsimp only [kind,pos,negIdx,sign]
  have hj := (support h _ p.1.property x hx).1
  have hp := p.1.property
  have hq := q.1.property
  rw [past h _ hq _ _ _ hx,past h _ hp _ _ _ hj,jj,
    future h _ hq _ _ _ hy,map_smul,future h _ hp _ _ _ hy,jo,jj,map_neg,tn h,neg_mul,
    future h _ hp _ _ _ (om h _ hq _ y hy),jj,
    future h _ hp _ _ _ hy,map_smul,past h _ hq _ _ _ (om h _ hp _ _ hj),jo,jj,tn h,neg_mul]
  simp only [smul_neg,smul_smul,neg_smul,mul_comm (sg (ε q.1.val) q.2),and_self]


variable [Fintype E]
omit h
def drift (P : n → Prop) [DecidablePred P] (B : K n) (d : ℂ) : Op n :=
  (∑ p : T P, ∑ q : T P, B (pos p) (pos q) • (kind (pos p) ∘ₗ kind (pos q))) + d • LinearMap.id

def row (P : n → Prop) [DecidablePred P] (v : n × Bool → ℂ) : Op n :=
  ∑ p : T P, v (pos p) • kind (pos p)

include h
lemma rows (v w : E → n × Bool → ℂ) (x y : Grass n) :
    (∑ e, θ (row P (v e) x) * row P (w e) y) =
      ∑ p : T P, ∑ q : T P, (∑ e, conj (v e (pos p)) * w e (pos q)) •
        (θ (kind (pos p) x) * kind (pos q) y) := by
  simp only [row,LinearMap.sum_apply,LinearMap.smul_apply,tsum h,h.smul,Finset.sum_mul_sum,
    smul_mul_smul_comm,Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

set_option maxHeartbeats 800000 in
/-- A reflected diagonal block and a Gram factor of the mixed block suffice. -/
theorem split (C : Matrix n n ℂ) (W : ι → ι → Matrix n n ℂ) (B : ι → K n)
    (v : E → ι → n × Bool → ℂ) (d : ℂ)
    (tr : ∀ i j, -trace (W i j)/4 = conj d + d)
    (pp : ∀ i j (p q : T P), kernel C (W i j) (pos p) (pos q) = B j (pos p) (pos q))
    (ff : ∀ i j (p q : T P), kernel C (W i j) (negIdx m p) (negIdx m q) *
        -(sign ε p * sign ε q) = conj (B i (pos p) (pos q)))
    (fp : ∀ i j (p q : T P), sign ε p * (kernel C (W i j) (negIdx m p) (pos q) -
        kernel C (W i j) (pos q) (negIdx m p)) = ∑ e, conj (v e i (pos p)) * v e j (pos q)) :
    SplitBy θ (half P) fun i j => heat C (W i j) := by
  let e := Fintype.equivFin E
  refine ⟨Fintype.card E, fun i => drift P (B i) d, fun r i => row P (v (e.symm r) i), ?_, ?_⟩
  · intro i s x hx hs
    have u : x ∈ stable (half P) s := ⟨hx,hs⟩
    constructor
    · change _ ∈ stable (half P) s
      simp only [drift,LinearMap.add_apply,LinearMap.sum_apply,LinearMap.smul_apply,
        LinearMap.comp_apply,LinearMap.id_apply]
      refine add_mem (Submodule.sum_mem _ fun p _ => Submodule.sum_mem _ fun q _ =>
        Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ u)
      simpa only [neg_neg] using odd h p (odd h q u)
    · intro r
      change _ ∈ stable (half P) (-s)
      simp only [row,LinearMap.sum_apply,LinearMap.smul_apply]
      exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (odd h p u)
  · intro i j s x hx y hy _ _
    rw [expand,four h,tr,← e.sum_comp]
    simp only [Equiv.symm_apply_apply]
    rw [rows h (fun a => v a i) (fun a => v a j)]
    have key (p q : T P) :=
      actions h p q x y hx hy
    have k (p q : T P) : kernel C (W i j) (negIdx m p) (pos q) * sign ε p +
        kernel C (W i j) (pos q) (negIdx m p) * -sign ε p =
        ∑ a, conj (v a i (pos p)) * v a j (pos q) := by rw [← fp]; ring
    simp only [(fun p q => (key p q).1),(fun p q => (key p q).2.1),
      (fun p q => (key p q).2.2.1),(fun p q => (key p q).2.2.2),smul_smul,pp,ff,
      ← add_smul,k]
    simp only [drift,LinearMap.add_apply,LinearMap.sum_apply,LinearMap.smul_apply,
      LinearMap.comp_apply,LinearMap.id_apply,h.add,tsum h,h.smul,add_smul,
      add_mul,mul_add,smul_mul_assoc,mul_smul_comm,Finset.sum_mul,Finset.mul_sum,Finset.sum_add_distrib]
    abel

example (C : Matrix n n ℂ) (W : ι → ι → Matrix n n ℂ) (B : ι → K n)
    (v : E → ι → n × Bool → ℂ) (d : ℂ)
    (tr : ∀ i j, -trace (W i j)/4 = conj d + d)
    (pp : ∀ i j (p q : T P), kernel C (W i j) (pos p) (pos q) = B j (pos p) (pos q))
    (ff : ∀ i j (p q : T P), kernel C (W i j) (negIdx m p) (negIdx m q) *
        -(sign ε p * sign ε q) = conj (B i (pos p) (pos q)))
    (fp : ∀ i j (p q : T P), sign ε p * (kernel C (W i j) (negIdx m p) (pos q) -
        kernel C (W i j) (pos q) (negIdx m p)) = ∑ e, conj (v e i (pos p)) * v e j (pos q)) :
    SplitBy θ (half P) fun i j => heat C (W i j) :=
  HeatBlocks.split h C W B v d tr pp ff fp

end
end TargetReconstruction.Step05.HeatBlocks
