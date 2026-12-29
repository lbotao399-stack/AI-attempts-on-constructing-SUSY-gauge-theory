import SmoothSupport

/-!
# Smooth tests supported in a given box

Choose a closed support K inside the admissible lift. Vanishing off K
is a condition on the function. The test norm used in estimates comes
from an actual smooth jet. No extension of a measurement beyond K is
required.
-/
noncomputable section
open UnitAddTorus
namespace E07.Review
variable {p h : ℕ} {K : Set (UnitAddTorus (Fin p))}

def boxSpace (K : Set (UnitAddTorus (Fin p))) :
    Submodule ℂ C(UnitAddTorus (Fin p), ℂ) where
  carrier := {f | (∃ J, SmoothJet J ∧ f = J []) ∧ ∀ x, x ∉ K → f x = 0}
  zero_mem' := ⟨⟨0,smooth_zero p,rfl⟩,fun _ _ => rfl⟩
  add_mem' := by
    rintro f g ⟨⟨J,d,rfl⟩,u⟩ ⟨⟨M,e,rfl⟩,v⟩
    exact ⟨⟨J+M,d.add e,rfl⟩,fun x hx => by simp [u x hx,v x hx]⟩
  smul_mem' := by
    rintro c f ⟨⟨J,d,rfl⟩,u⟩
    exact ⟨⟨c • J,d.smul c,rfl⟩,fun x hx => by simp [u x hx]⟩

def boxTest (J : Jet p) (d : SmoothJet J) (off : ∀ x, x ∉ K → J [] x = 0) : boxSpace K :=
  ⟨J [], ⟨J,d,rfl⟩,off⟩

private def emptySlot (p h : ℕ) : Slots p h :=
  ⟨⟨0,Nat.succ_pos _⟩,Fin.elim0⟩

private theorem empty_value (J : Jet p) (h : ℕ) :
    window h J (emptySlot p h) = J [] := by
  simp [emptySlot,window]

def multiplyCutoff (h : ℕ) (M : Jet p) (d : SmoothJet M)
    (off : ∀ x, x ∉ K → M [] x = 0) : smoothSpace p h →ₗ[ℂ] boxSpace K where
  toFun f := ⟨M [] * f.val (emptySlot p h), by
    obtain ⟨J,e,eq⟩ := smooth_representative f
    rw [eq,empty_value]
    exact ⟨⟨productJet M J,d.product e,rfl⟩,fun x hx => by simp [off x hx]⟩⟩
  map_add' := by
    intro f g
    apply Subtype.ext
    exact mul_add _ _ _
  map_smul' := by
    intro c f
    apply Subtype.ext
    change M [] * (c • f.val (emptySlot p h)) = c • (M [] * f.val (emptySlot p h))
    rw [mul_smul_comm]

theorem multiplyCutoff_eq (M J : Jet p) (d : SmoothJet M) (e : SmoothJet J)
    (off : ∀ x, x ∉ K → M [] x = 0) (h : ℕ) :
    multiplyCutoff h M d off (smoothTest h J e) =
      boxTest (K := K) (productJet M J) (d.product e)
        (fun x hx => by change (M [] * J []) x = 0; simp [off x hx]) := by
  apply Subtype.ext
  change M [] * window h J (emptySlot p h) = M [] * J []
  rw [empty_value]

theorem cutoff_recovers (M J : Jet p) (d : SmoothJet M) (e : SmoothJet J)
    (off : ∀ x, x ∉ K → M [] x = 0) (h : ℕ)
    (small : ∀ x, x ∉ K → J [] x = 0) (plateau : ∀ x, J [] x ≠ 0 → M [] x = 1) :
    multiplyCutoff h M d off (smoothTest h J e) = boxTest J e small := by
  rw [multiplyCutoff_eq]
  apply Subtype.ext
  change M [] * J [] = J []
  ext x
  by_cases hx : J [] x = 0
  · simp [hx]
  · simp [plateau x hx]

#print axioms E07.Review.boxSpace
#print axioms E07.Review.boxTest
#print axioms E07.Review.multiplyCutoff
#print axioms E07.Review.multiplyCutoff_eq
#print axioms E07.Review.cutoff_recovers
end E07.Review
