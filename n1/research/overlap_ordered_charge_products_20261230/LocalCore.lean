import FixedLetter
import LocalSmoothCore

/-!
# Polynomials on the original local core

Both inclusions are algebraic and precede all limiting arguments.
-/
noncomputable section
open GoT
namespace LocalCharge
variable {T : Theory}

def Polynomial (T : Theory) (A : Module.End ℂ T.U.smooth) : Prop :=
  ∀ I : Type, Poly (alphabet T (fixed I)) (constOp I A)

theorem single_poly (T : Theory) (l : List (T.L × Test))
    (c : ∀ p ∈ l, HasCompactSupport p.2) :
    Polynomial T (l.map fun p => T.field p.1 p.2).prod := by
  intro I
  induction l with
  | nil => exact .unit
  | cons p l ih =>
    have a : (fun _ : I => p.2) ∈ fixed I := ⟨p.2,c p List.mem_cons_self,rfl⟩
    exact .mul (alphabet_gen p.1 a) (ih fun x hx => c x (List.mem_cons_of_mem p hx))

theorem represent {v} (hv : v ∈ T.localVectors) :
    ∃ A, Polynomial T A ∧ A T.Ω = v := by
  unfold Theory.localVectors at hv
  induction hv using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨l,hl,rfl⟩ := hu
    exact ⟨_,single_poly T l hl,rfl⟩
  | zero =>
    refine ⟨(0:ℂ) • 1, fun _ => .scalar 0 .unit, ?_⟩
    simp
  | add x y _ _ a b =>
    obtain ⟨A,p,rfl⟩ := a
    obtain ⟨B,q,rfl⟩ := b
    exact ⟨A+B,fun I => .plus (p I) (q I),rfl⟩
  | smul c x _ a =>
    obtain ⟨A,p,rfl⟩ := a
    exact ⟨c • A, fun I => .scalar c (p I),rfl⟩

theorem local_apply {A} (a : Polynomial T A) {v} (hv : v ∈ T.localVectors) :
    A v ∈ T.localVectors := by
  suffices aux : ∀ B, Poly (alphabet T (fixed Unit)) B →
      ∀ z ∈ T.localVectors, B () z ∈ T.localVectors from aux _ (a Unit) _ hv
  intro B p
  induction p with
  | gen h =>
    obtain ⟨V, _, ⟨g,c,rfl⟩, rfl⟩ := h
    exact fun _ h => field_local V g c h
  | unit => exact fun _ h => h
  | plus _ _ a b => exact fun _ h => Submodule.add_mem _ (a _ h) (b _ h)
  | mul _ _ a b => exact fun _ h => a _ (b _ h)
  | scalar c _ a => exact fun _ h => Submodule.smul_mem _ c (a _ h)

#print axioms LocalCharge.Polynomial
#print axioms LocalCharge.single_poly
#print axioms LocalCharge.represent
#print axioms LocalCharge.local_apply
end LocalCharge
