import XuGap.HookCharge

/-!
# i[L,A] on fixed local words

Take the ring to be the endomorphisms of the common smooth domain.
The commutator is even. A product needs only the largest of finitely
many radii, and no relative separation between its factors.
-/
noncomputable section
open Filter Topology Set
open scoped ContDiff ENat
namespace XuGap

variable {U : Type*} [Ring U] [Algebra ℂ U]

def probeWord (A : U) : U →ₗ[ℝ] U :=
  (Complex.I • (LinearMap.mulRight ℂ A - LinearMap.mulLeft ℂ A) : Module.End ℂ U).restrictScalars ℝ

theorem probeWord_apply (A Z : U) : probeWord A Z = Complex.I • (Z*A - A*Z) := rfl

def coordinateCharge (D : TripleIndex → HookFn →ₗ[ℝ] U) (j : HookIdx) (R : ℝ) : U :=
  hookCharge D (fun i => if i = j then 1 else 0) R

variable {D : TripleIndex → HookFn →ₗ[ℝ] U} {P : HookIdx → U} {A : U}

theorem hook_ward_identity {K : Set Momentum} {B : RaisedStress U K}
    {J : DualCurrent U K} {c : ℝ} {R : ℝ} (hr : 0 < R) (hs : apart (hookShell R) K)
    (hd : WeakHook (fun p => (probeWord A).comp (D p)) B J c)
    (hp : StressLaw B (fun i => probeWord A (P i)) R) (j : HookIdx) :
    Complex.I • (coordinateCharge D j R * A - A * coordinateCharge D j R) =
      Complex.I • (P j * A - A * P j) := by
  have h := hd.ward hr hs hp (fun i => if i = j then 1 else 0)
  change probeWord A (coordinateCharge D j R) = probeWord A (P j)
  simp only [coordinateCharge,hookCharge,map_sum]
  simpa only [hookCharge,LinearMap.comp_apply,ite_smul,one_smul,zero_smul,
    Finset.sum_ite_eq',Finset.mem_univ,if_true] using h

/-- Local action using the derivative convention i[P,A]. -/
def TranslatesOn (D : TripleIndex → HookFn →ₗ[ℝ] U) (P : HookIdx → U) (A : U) : Prop :=
  ∀ᶠ R in atTop, ∀ j, Commute (coordinateCharge D j R - P j) A

theorem hook_translates {K : Set Momentum} (hc : IsCompact K) {B : RaisedStress U K}
    {J : DualCurrent U K} {c : ℝ}
    (hd : WeakHook (fun p => (probeWord A).comp (D p)) B J c)
    (hp : ∀ᶠ R in atTop, StressLaw B (fun i => probeWord A (P i)) R) :
    TranslatesOn D P A := by
  filter_upwards [eventually_gt_atTop 0,hookShell_eventual hc,hp] with R hr hs h
  intro j
  have e := smul_right_injective _ Complex.I_ne_zero (hook_ward_identity hr hs hd h j)
  show (coordinateCharge D j R - P j) * A = A * (coordinateCharge D j R - P j)
  rw [sub_mul,mul_sub,← sub_eq_zero,sub_sub_sub_comm,e,sub_self]

theorem TranslatesOn.word (l : List U) (h : ∀ A ∈ l, TranslatesOn D P A) :
    TranslatesOn D P l.prod := by
  induction l with
  | nil =>
    exact Eventually.of_forall (fun _ _ => Commute.one_right _)
  | cons X l ih =>
    have ht := ih (fun A ha => h A (List.mem_cons_of_mem X ha))
    filter_upwards [h X List.mem_cons_self,ht] with R hx hR
    intro j
    exact (hx j).mul_right (hR j)

theorem TranslatesOn.action (h : TranslatesOn D P A) :
    ∀ᶠ R in atTop, ∀ j, Complex.I •
      (coordinateCharge D j R * A - A * coordinateCharge D j R) =
      Complex.I • (P j * A - A * P j) := by
  filter_upwards [h] with R hR
  intro j
  have e := (hR j).eq
  rw [sub_mul,mul_sub,← sub_eq_zero,sub_sub_sub_comm,sub_eq_zero] at e
  exact congrArg (Complex.I • ·) e

#print axioms XuGap.probeWord_apply
#print axioms XuGap.hook_ward_identity
#print axioms XuGap.hook_translates
#print axioms XuGap.TranslatesOn.word
#print axioms XuGap.TranslatesOn.action

end XuGap
