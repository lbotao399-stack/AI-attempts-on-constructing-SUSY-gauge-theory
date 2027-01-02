import Retuned
import Paper.Variation

/-! # Fine links invisible to the physical fermion and all ordered columns

The transverse coordinates 1 and 2 of every selected base point are
even. Distinct selected links never occur together in one plaquette.
The statement allows an arbitrary simultaneous change of their values. -/
namespace Paper.Occupied
open ConnectedCutoff
noncomputable section
variable {N : ℕ+}

def hiddenLink (x : Lattice N) : Lattice (N*2) × Fin 4 :=
  (fineSite x - unitStep 1 - unitStep 2, 0)

theorem hiddenLink_injective : Function.Injective (hiddenLink (N:=N)) := by
  intro x y h
  apply site_injective (N:=N)
  have e := congrArg (fun p : Lattice (N*2) × Fin 4 => p.1 + unitStep 2 + unitStep 1) h
  simpa only [hiddenLink,sub_add_cancel] using e

theorem hiddenLink_card (N : ℕ+) :
    (Finset.univ.image (hiddenLink (N:=N))).card = N.val^4 := by
  rw [Finset.card_image_of_injective _ hiddenLink_injective,Finset.card_univ]
  simp [Lattice,ZMod.card]

theorem hiddenLink_shift_ne (x y : Lattice N) (i : Fin 4) :
    (hiddenLink x).1 + unitStep i ≠ (hiddenLink y).1 := by
  intro h
  apply site_odd y x i
  calc
    _ = ((hiddenLink x).1 + unitStep i) + unitStep 2 + unitStep 1 := by
      simp only [hiddenLink]
      abel
    _ = fineSite y := by rw [h]; simp only [hiddenLink,sub_add_cancel]

theorem hiddenLink_disjoint (x : Lattice (N*2)) (i j k : Fin 4)
    (h : (x,j) ∈ Set.range (hiddenLink (N:=N))) :
    (x + unitStep i,k) ∉ Set.range (hiddenLink (N:=N)) := by
  obtain ⟨y,hy⟩ := h
  rintro ⟨z,hz⟩
  have ey : (hiddenLink y).1 = x := congrArg Prod.fst hy
  have ez : (hiddenLink z).1 = x + unitStep i := congrArg Prod.fst hz
  exact hiddenLink_shift_ne y z i (by rw [ey,ez])

private theorem hidden_coordinate (x y : Lattice N) (i : Fin 4) :
    fineSite x i - 1 ≠ fineSite y i := by
  intro h
  have k : fineSite y i + 1 = fineSite x i := eq_sub_iff_add_eq.mp h.symm
  simp only [fineSite] at k
  have c := congrArg (ZMod.castHom
    (show 2 ∣ (N*2 : ℕ+).val from ⟨N.val,by simp [mul_comm]⟩) (ZMod 2)) k
  simp only [map_add,map_one,map_natCast] at c
  push_cast at c
  rw [show (2:ZMod 2)=0 from rfl,zero_mul,zero_mul] at c
  exact absurd c (by decide)

theorem hiddenLink_not_fine (x : Lattice N) (j : Fin 4) :
    (fineSite x,j) ∉ Set.range (hiddenLink (N:=N)) := by
  rintro ⟨y,hy⟩
  have e := congrArg (fun p : Lattice (N*2) × Fin 4 => p.1 1) hy
  apply hidden_coordinate y x 1
  simp [hiddenLink,unitStep] at e
  change fineSite y 1 - 1 - 0 = fineSite x 1 at e
  simpa only [sub_zero] using e

theorem hiddenLink_not_step (x : Lattice N) (i j : Fin 4) :
    (fineSite x + unitStep i,j) ∉ Set.range (hiddenLink (N:=N)) := by
  rintro ⟨y,hy⟩
  by_cases h : i = 1
  · subst i
    have e := congrArg (fun p : Lattice (N*2) × Fin 4 => p.1 2) hy
    apply hidden_coordinate y x 2
    simp [hiddenLink,unitStep] at e
    change fineSite y 2 - 0 - 1 = fineSite x 2 + 0 at e
    simpa only [sub_zero,add_zero] using e
  · have e := congrArg (fun p : Lattice (N*2) × Fin 4 => p.1 1) hy
    apply hidden_coordinate y x 1
    simp [hiddenLink,unitStep,h] at e
    change fineSite y 1 - 1 - 0 = fineSite x 1 + 0 at e
    simpa only [sub_zero,add_zero] using e

variable {U V : GaugeField (N*2)}
    (h : ∀ e, e ∉ Set.range (hiddenLink (N:=N)) → U e = V e)
include h

theorem hidden_fermionLinks : fermionLinks U = fermionLinks V := by
  funext ⟨x,i⟩
  change U (fineSite x,i) * U (fineSite x + unitStep i,i) =
    V (fineSite x,i) * V (fineSite x + unitStep i,i)
  rw [h _ (hiddenLink_not_fine x i),h _ (hiddenLink_not_step x i i)]

theorem hidden_plaquette (x : Lattice N) (i j : Fin 4) :
    plaquette U (fineSite x) i j = plaquette V (fineSite x) i j := by
  rw [plaquette,plaquette,h _ (hiddenLink_not_fine x i),h _ (hiddenLink_not_step x i j),
    h _ (hiddenLink_not_fine x j),h _ (hiddenLink_not_step x j i)]

theorem hidden_latticeField (x : Lattice N) (m : Field) :
    latticeField x U m = latticeField x V m := by
  cases m with
  | bilinear b => rfl
  | strength i j a => simp only [latticeField,fieldStrength,hidden_plaquette h]

theorem hidden_column {k : ℕ} (x : Fin k → Lattice N)
    (l : Fin k → Field) (Z : Matrix Field Field ℂ) :
    column x l Z U = column x l Z V := by
  simp only [column,hidden_latticeField h]

theorem hidden_column_berezin (cut : Lattice N) {k : ℕ} (x : Fin k → Lattice N)
    (l : Fin k → Field) (Z : Matrix Field Field ℂ) :
    berezin (gaussian (onSpin chargeConj * overlap cut (fermionLinks U)) * column x l Z U) =
    berezin (gaussian (onSpin chargeConj * overlap cut (fermionLinks V)) * column x l Z V) := by
  rw [hidden_fermionLinks h,hidden_column h]

end
end Paper.Occupied
