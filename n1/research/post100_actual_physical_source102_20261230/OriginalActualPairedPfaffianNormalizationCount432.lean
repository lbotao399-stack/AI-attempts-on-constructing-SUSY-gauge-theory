import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Push
open Matrix Equiv
open scoped BigOperators
noncomputable section
namespace U08Norm
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Exact literal paired skew matrix in author Paper.pairing. -/
def pairedJ (e : ι × Bool ≃ ι × Bool) : Matrix (ι × Bool) (ι × Bool) ℂ :=
  Matrix.of fun p q =>
    if (e.symm p).1=(e.symm q).1 then (if (e.symm p).2=(e.symm q).2 then 0 else if (e.symm q).2 then 1 else -1) else 0

omit [Fintype ι] in
theorem pairedJ_apply (e : ι × Bool ≃ ι × Bool) (x y : ι × Bool) :
    pairedJ e (e x) (e y) =
      if x.1=y.1 then (if x.2=y.2 then 0 else if y.2 then 1 else -1) else 0 := by
  simp [pairedJ]

/-- Exact literal body of author Paper.pfaffian at this paired index. -/
def signedPairSum (e : ι × Bool ≃ ι × Bool) (A : Matrix (ι × Bool) (ι × Bool) ℂ) : ℂ :=
  ∑ s : Perm (ι × Bool), (Perm.sign s : ℤ) * ∏ i, A (e (s (i,false))) (e (s (i,true)))

def Blocked (s : Perm (ι × Bool)) : Prop :=
  ∀ i, (s (i,false)).1 = (s (i,true)).1

instance blockedDecidable : DecidablePred (Blocked (ι := ι)) :=
  fun s => inferInstanceAs (Decidable (∀ i, (s (i,false)).1 = (s (i,true)).1))

def mkBlocked (p : Perm ι) (q : ι → Perm Bool) : {s : Perm (ι × Bool) // Blocked s} :=
  ⟨(Equiv.prodCongrLeft fun _ : Bool => p)*(Equiv.prodCongrRight q), fun _ => rfl⟩

omit [DecidableEq ι] in
theorem mkBlocked_bij : Function.Bijective (fun x : Perm ι × (ι → Perm Bool) => mkBlocked x.1 x.2) := by
  classical
  constructor
  · intro ⟨p,q⟩ ⟨p',q'⟩ h
    have h' := congrArg Subtype.val h
    refine Prod.ext ?_ ?_
    · ext i
      exact congrArg Prod.fst (Equiv.congr_fun h' (i,false))
    · funext i
      ext b
      exact congrArg Prod.snd (Equiv.congr_fun h' (i,b))
  · rintro ⟨s,h⟩
    have hs : ∀ i b, s (i,b)=((s (i,false)).1,(s (i,b)).2) := by
      intro i b; cases b
      · rfl
      · exact Prod.ext (h i).symm rfl
    have inj : Function.Injective fun i => (s (i,false)).1 := by
      intro i j hij
      have ne : (s (i,false)).2≠(s (i,true)).2 := fun q => by
        have hh := s.injective (Prod.ext (h i) q)
        exact Bool.false_ne_true (congrArg Prod.snd hh)
      have z : (s (j,false)).2=(s (i,false)).2 ∨ (s (j,false)).2=(s (i,true)).2 := by
        revert ne; generalize (s (i,false)).2=a; generalize (s (i,true)).2=b; generalize (s (j,false)).2=c
        revert a b c; decide
      rcases z with q | q
      · have hh := s.injective (a₁:=(j,false)) (a₂:=(i,false)) (Prod.ext hij.symm q)
        exact (congrArg Prod.fst hh).symm
      · have hh := s.injective (a₁:=(j,false)) (a₂:=(i,true)) (Prod.ext (hij.symm.trans (h i)) q)
        exact (congrArg Prod.fst hh).symm
    let p : Perm ι := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp inj)
    have flip : ∀ i, Function.Injective fun b => (s (i,b)).2 := by
      intro i a b hab
      have hh := s.injective (a₁:=(i,a)) (a₂:=(i,b)) (by rw [hs i a,hs i b]; exact Prod.ext rfl hab)
      exact congrArg Prod.snd hh
    let q : ι → Perm Bool := fun i => Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (flip i))
    refine ⟨(p,q),Subtype.ext ?_⟩
    apply Equiv.ext
    rintro ⟨i,b⟩
    exact (hs i b).symm

theorem blocked_count : Fintype.card {s : Perm (ι × Bool) // Blocked s} =
    2^(Fintype.card ι) * Nat.factorial (Fintype.card ι) := by
  classical
  rw [← Fintype.card_congr (Equiv.ofBijective _ (mkBlocked_bij (ι := ι)))]
  rw [Fintype.card_prod,Fintype.card_perm,Fintype.card_fun,Fintype.card_perm]
  simp [mul_comm]

theorem blocked_term (e : ι × Bool ≃ ι × Bool) (s : Perm (ι × Bool)) :
    ((Perm.sign s : ℤ):ℂ)*∏ i, pairedJ e (e (s (i,false))) (e (s (i,true))) =
      if Blocked s then 1 else 0 := by
  by_cases h : Blocked s
  · rw [if_pos h]
    obtain ⟨⟨p,q⟩,hz⟩ := (mkBlocked_bij (ι := ι)).2 ⟨s,h⟩
    have hs := congrArg Subtype.val hz
    change (Equiv.prodCongrLeft fun _ : Bool => p)*(Equiv.prodCongrRight q)=s at hs
    rw [← hs,Perm.sign_mul,Perm.sign_prodCongrLeft,Perm.sign_prodCongrRight]
    simp
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [pairedJ_apply,if_pos rfl]
    generalize q i=t
    have ht : t=1 ∨ t=Equiv.swap false true := by revert t; decide
    rcases ht with rfl | rfl <;> simp
  · rw [if_neg h]
    unfold Blocked at h
    push Not at h
    obtain ⟨i,hi⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [pairedJ_apply,if_neg hi]),mul_zero]

theorem pf_pair_count :
    signedPairSum (Equiv.refl (ι × Bool)) (pairedJ (Equiv.refl (ι × Bool))) =
      (2:ℂ)^(Fintype.card ι) * (Nat.factorial (Fintype.card ι):ℂ) := by
  classical
  unfold signedPairSum
  simp_rw [blocked_term]
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard : (Finset.univ.filter (Blocked (ι := ι))).card =
      Fintype.card {s : Perm (ι × Bool) // Blocked s} := by
    rw [Fintype.card_subtype]
  rw [hcard,blocked_count]
  push_cast
  rfl

#print axioms U08Norm.mkBlocked_bij
#print axioms U08Norm.blocked_count
#print axioms U08Norm.blocked_term
#print axioms U08Norm.pf_pair_count
end U08Norm
