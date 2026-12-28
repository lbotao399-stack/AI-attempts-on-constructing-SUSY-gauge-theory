import XuGap.OccupiedCharacteristic

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Contact factors act as the identity on the first surviving degree

Each nonconstant term applies two right deletions. This argument
is entirely on the undivided functionals.
-/

variable {I : Type} [Fintype I] {k m : ℕ} {V W : Ket I}

def SilentBelow (m : ℕ) (V : Ket I) : Prop :=
  ∀ k, k < m → ∀ f : Fin k → Test I, V (blade f) = 0


theorem SilentBelow.remove (h : SilentBelow m V) (u : Test I) :
    SilentBelow (m+1) (V.comp (remove u)) := by
  intro k hk f
  rw [LinearMap.comp_apply]
  cases k with
  | zero => rw [blade_nil,remove_empty,map_zero]
  | succ k =>
    obtain ⟨g,v,rfl⟩ : ∃ (g : Fin k → Test I) (v : Test I), f = Fin.snoc g v :=
      ⟨Fin.init f,f (Fin.last k),(Fin.snoc_init_self f).symm⟩
    have t := h k (by omega)
    rw [exterior_contact,map_sub,map_smul,map_sum,t,smul_zero]
    simp only [map_smul,t,smul_zero,sum_const_zero,sub_zero]

def KeepsLeading (P : Bra I) : Prop :=
  ∀ (m : ℕ) (V : Ket I), SilentBelow m V →
    ∀ k, k ≤ m → ∀ f : Fin k → Test I, times P V (blade f) = V (blade f)

theorem KeepsLeading.silence {P : Bra I} (p : KeepsLeading P) (h : SilentBelow m V) :
    SilentBelow m (times P V) := fun k t f => (p m V h k t.le f).trans (h k t f)

theorem KeepsLeading.prod {P Q : Bra I} (p : KeepsLeading P) (q : KeepsLeading Q) :
    KeepsLeading (P * Q) := by
  intro m W h k hk f
  rw [← times_mul,q _ _ (p.silence h) _ hk,p _ _ h _ hk]

theorem keep_one : KeepsLeading (1 : Bra I) := by
  intro m V h k hk f
  rw [times_one]

theorem keep_pair (t : ℂ) (u v : Test I) : KeepsLeading (factorPair t u v) := by
  intro m V h k hk f
  have d : V (remove u (remove v (blade f))) = 0 :=
    ((h.remove u).remove v) k (by omega) f
  rw [times,LinearMap.comp_apply,act_pair,map_sub,map_smul,d,smul_zero,sub_zero]

variable {n : ℕ} [NeZero n]

theorem direct_leading (r : ℕ) : KeepsLeading (direct n r) := by
  induction r with
  | zero => exact keep_one
  | succ _ ih => exact ih.prod (keep_pair _ _ _)

theorem inverse_leading (r : ℕ) : KeepsLeading (inverse n r) := by
  induction r with
  | zero => exact keep_one
  | succ _ ih => exact (keep_pair _ _ _).prod ih

#print axioms XuGap.OriginalMeasure.Occupied.SilentBelow.remove
#print axioms XuGap.OriginalMeasure.Occupied.KeepsLeading.silence
#print axioms XuGap.OriginalMeasure.Occupied.KeepsLeading.prod
#print axioms XuGap.OriginalMeasure.Occupied.keep_one
#print axioms XuGap.OriginalMeasure.Occupied.keep_pair
#print axioms XuGap.OriginalMeasure.Occupied.direct_leading
#print axioms XuGap.OriginalMeasure.Occupied.inverse_leading

end XuGap.OriginalMeasure.Occupied
