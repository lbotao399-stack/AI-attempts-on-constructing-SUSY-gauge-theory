import ChargeLimit.Assemble
import Paper.Target

/-! Grading, adjoints and ordered products for the literal field list of
Paper.Target. The adjoint matrix is used in the order fixed by the article. -/
noncomputable section
open Paper
open scoped InnerProductSpace
namespace ChargeLimit.Physical

abbrev Word := List (Paper.Field × Test)
abbrev Op (T : QuantumTheory) := Module.End ℂ T.domain

/-- The part of Wightman theory needed before the restriction to the
physical subspace. In particular there is *no cyclicity assumption* here. -/
structure Kinematics (T : QuantumTheory) : Prop where
  vacuum_mem : T.vacuum ∈ T.domain
  linear : ∀ l (z : ℂ) f g ψ, T.field l (z • f + g) ψ = z • T.field l f ψ + T.field l g ψ
  adjoint : ∀ l f g (ψ χ : T.domain), (∀ x, g x = star (f x)) →
    ⟪(T.field l f ψ : T.H), χ⟫_ℂ = ∑ m, conjugation l m * ⟪(ψ:T.H), T.field m g χ⟫_ℂ
  poincare_one : T.poincare 0 1 = .refl ℂ T.H
  poincare_mul : ∀ (a b : X) A B,
    T.poincare (a + WithLp.toLp 2 (Matrix.mulVec (lorentz A) b.ofLp)) (A*B) =
    (T.poincare b B).trans (T.poincare a A)
  poincare_domain : ∀ a A, ∀ ψ ∈ T.domain, T.poincare a A ψ ∈ T.domain
  vacuum_invariant : ∀ a A, T.poincare a A T.vacuum = T.vacuum
  covariant : ∀ a A l f g (ψ χ : T.domain),
    (∀ x : X, g (a + WithLp.toLp 2 (Matrix.mulVec (lorentz A) x.ofLp)) = f x) →
    T.poincare a A ψ = χ →
    T.poincare a A (T.field l f ψ) = ∑ m, covariance A l m • (T.field m g χ : T.H)
  local_ : ∀ l m (f g : Test), (∀ x ∈ tsupport f, ∀ y ∈ tsupport g,
    lorentzForm (x-y) (x-y) < 0) → ∀ ψ,
    T.field l f (T.field m g ψ) =
    (open Classical in if l.fermionic ∧ m.fermionic then -1 else 1 : ℂ) •
    T.field m g (T.field l f ψ)

/-- The common domain and continuity assumptions used to construct
the charges. No forward spectrum, complex tube, interaction, or
uniqueness of the invariant vector occurs here. -/
structure SectorBase (T : QuantumTheory) : Prop extends Kinematics T where
  cyclic : Dense (Submodule.span ℂ {ψ : T.H | ∃ w, ψ = T.word w ⟨T.vacuum,vacuum_mem⟩} : Set T.H)
  tempered : ∀ l (ψ χ : T.domain), Continuous fun f => ⟪(ψ:T.H), T.field l f χ⟫_ℂ
  poincare_continuous : ∀ ψ, Continuous fun p : X × Matrix.SpecialLinearGroup (Fin 2) ℂ =>
    T.poincare p.1 p.2 ψ
  momentum_domain : ∀ μ, ∀ ψ ∈ T.domain, DifferentiableAt ℝ
    (fun t : ℝ => T.poincare (t • EuclideanSpace.single μ 1) 1 ψ) 0

theorem base {T : QuantumTheory} (W : IsWightman T) : SectorBase T :=
  ⟨⟨W.vacuum_mem,W.linear,W.adjoint,W.poincare_one,W.poincare_mul,W.poincare_domain,
   W.vacuum_invariant,W.covariant,W.local_⟩,W.cyclic,W.tempered,W.poincare_continuous,
   W.momentum_domain⟩

instance {T : QuantumTheory} : Coe (IsWightman T) (SectorBase T) := ⟨base⟩

theorem kinBase {T : QuantumTheory} (W : SectorBase T) : Kinematics T := W.toKinematics

theorem kin {T : QuantumTheory} (W : IsWightman T) : Kinematics T := kinBase (base W)

def parity : Paper.Field → Bool
  | .bilinear _ => false
  | .strength _ _ _ => true

def grade : Word → Bool
  | [] => false
  | (l,_) :: w => xor (parity l) (grade w)

def sign (p : Bool) : ℂ := if p then -1 else 1

lemma sign_xor (p q : Bool) : sign (xor p q) = sign p * sign q := by
  cases p <;> cases q <;> simp [sign]

lemma sign_sq (p : Bool) : sign p * sign p = 1 := by cases p <;> simp [sign]

def truncate (n : ℕ) (w : Word) : Word := w.map fun e => (e.1,cut n e.2)
@[simp] lemma grade_truncate (n : ℕ) (w : Word) : grade (truncate n w) = grade w := by
  induction w with
  | nil => rfl
  | cons e w ih => rcases e with ⟨l,f⟩; exact congrArg (xor (parity l)) ih

variable {T : QuantumTheory}

def product (T : QuantumTheory) : Word → Op T
  | [] => 1
  | (l,f) :: w => T.field l f * product T w

theorem product_word (T : QuantumTheory) (w : Word) (u : T.domain) :
    product T w u = T.word w u := by
  induction w with
  | nil => rfl
  | cons e w ih =>
    rcases e with ⟨l,f⟩
    change T.field l f (product T w u) = T.field l f (T.word w u)
    rw [ih]

def dagger (T : QuantumTheory) (l : Paper.Field) (f : Test) : Op T :=
  ∑ m, conjugation l m • T.field m (mirror f)

def reverseProduct (T : QuantumTheory) : Word → Op T
  | [] => 1
  | (l,f) :: w => reverseProduct T w * dagger T l f

def Adj (A B : Op T) : Prop :=
  ∀ u v : T.domain, ⟪(B u : T.H),(v:T.H)⟫_ℂ = ⟪(u:T.H),(A v : T.H)⟫_ℂ

namespace Adj

theorem one (T : QuantumTheory) : Adj (T:=T) 1 1 := fun _ _ => rfl
theorem zero (T : QuantumTheory) : Adj (T:=T) 0 0 := by intro u v; simp

variable {A B C D : Op T}

theorem symm (h : Adj A B) : Adj B A := by
  intro u v
  exact (inner_conj_symm (A u:T.H) (v:T.H)).symm.trans
    ((congrArg (star : ℂ → ℂ) (h v u).symm).trans (inner_conj_symm (u:T.H) (B v:T.H)))

theorem mul (h : Adj A B) (g : Adj C D) : Adj (A*C) (D*B) := by
  intro u v
  simp only [Module.End.mul_apply, g _ _, h _ _]

theorem smul (h : Adj A B) (z : ℂ) : Adj (z • A) (star z • B) := by
  intro u v
  simp only [LinearMap.smul_apply,Submodule.coe_smul,inner_smul_left,inner_smul_right]
  rw [h u v]
  simp

theorem add (h : Adj A B) (g : Adj C D) : Adj (A+C) (B+D) := by
  intro u v
  simp only [LinearMap.add_apply,Submodule.coe_add,inner_add_left,inner_add_right,h _ _,g _ _]

theorem sum {ι : Type*} (s : Finset ι) {a b : ι → Op T} (h : ∀ i ∈ s, Adj (a i) (b i)) :
    Adj (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero T
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

end Adj

theorem field_adj (W : Kinematics T) (l : Paper.Field) (f : Test) :
    Adj (T.field l f) (dagger T l f) := by
  apply Adj.symm
  intro u v
  rw [W.adjoint l f (mirror f) u v (fun _ => rfl)]
  simp only [dagger,LinearMap.sum_apply,LinearMap.smul_apply,Submodule.coe_sum,
    Submodule.coe_smul,inner_sum,inner_smul_right]

theorem product_adj (W : Kinematics T) (w : Word) : Adj (product T w) (reverseProduct T w) := by
  induction w with
  | nil => exact Adj.one T
  | cons e w ih =>
    rcases e with ⟨l,f⟩
    exact (field_adj W l f).mul ih

theorem field_sub (W : Kinematics T) (l : Paper.Field) (f g : Test) (u : T.domain) :
    T.field l (f-g) u = T.field l f u - T.field l g u := by
  simpa only [neg_one_smul, sub_eq_add_neg, add_comm] using W.linear l (-1) g f u

theorem field_zero (W : Kinematics T) (l : Paper.Field) (u : T.domain) :
    T.field l 0 u = 0 := by
  simpa using field_sub W l 0 0 u

theorem field_smul (W : Kinematics T) (l : Paper.Field) (z : ℂ) (f : Test) (u : T.domain) :
    T.field l (z • f) u = z • T.field l f u := by
  simpa [field_zero W] using W.linear l z f 0 u

structure Energy (T : QuantumTheory) where
  E : Scale T.domain
  bounded : ∀ l, E.TameField (T.field l)

theorem word_acts (W : Kinematics T) (G : Energy T) (w : Word) :
    G.E.Acts (fun _ => product T w) (fun n => product T (truncate n w)) ∧
    G.E.Acts (fun _ => reverseProduct T w) (fun n => reverseProduct T (truncate n w)) := by
  induction w with
  | nil => exact ⟨Scale.Acts.id _,Scale.Acts.id _⟩
  | cons e w ih =>
    rcases e with ⟨l,f⟩
    have hd : G.E.Acts (fun _ => dagger T l f) (fun n => dagger T l (cut n f)) := by
      simp only [dagger,mirror_cut]
      apply Scale.Acts.sum
      intro m _
      exact ((G.bounded m).cut (field_smul W m) (field_sub W m) (mirror f)).smul _
    exact ⟨((G.bounded l).cut (field_smul W l) (field_sub W l) f).mul ih.1, ih.2.mul hd⟩

end ChargeLimit.Physical
