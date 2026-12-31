import Paper.Target
import Paper.Haar
import Mathlib.Logic.Equiv.Set

/-! The actual fine links consumed by the literal hard-two fermion
pushdown are disjoint from the held first-link roster. Holds even N=1. -/
namespace Step17Source.Occupied.HardTwo
noncomputable section
open Matrix Complex MeasureTheory
open scoped Matrix BigOperators

abbrev CoarseLink (N : ℕ+) := Paper.Lattice N × Fin 4
abbrev FineLink (N : ℕ+) := Paper.Lattice (N*2) × Fin 4

variable (N : ℕ+)

def firstLink (e : CoarseLink N) : FineLink N := (Paper.fineSite e.1,e.2)
def secondLink (e : CoarseLink N) : FineLink N := (Paper.fineSite e.1 + Paper.unitStep e.2,e.2)

theorem fineSite_val (x : Paper.Lattice N) (i : Fin 4) :
    (Paper.fineSite x i).val=2*(x i).val+1 := by
  unfold Paper.fineSite
  apply ZMod.val_natCast_of_lt
  have h := ZMod.val_lt (x i)
  change 2*(x i).val+1 < N.val*2
  omega

theorem fineSite_injective : Function.Injective (Paper.fineSite (N:=N)) := by
  intro x y h
  funext i
  have e : 2*(x i).val+1=2*(y i).val+1 := by
    simpa only [fineSite_val N] using congrArg ZMod.val (congrFun h i)
  apply ZMod.val_injective
  omega

theorem firstLink_injective : Function.Injective (firstLink N) := by
  rintro ⟨x,i⟩ ⟨y,j⟩ h
  have e : i=j := congrArg Prod.snd h
  subst j
  have he : Paper.fineSite x=Paper.fineSite y := congrArg Prod.fst h
  rw [fineSite_injective N he]

theorem secondLink_injective : Function.Injective (secondLink N) := by
  rintro ⟨x,i⟩ ⟨y,j⟩ h
  have e : i=j := congrArg Prod.snd h
  subst j
  have he : Paper.fineSite x + Paper.unitStep (N:=N*2) i =
      Paper.fineSite y + Paper.unitStep i := congrArg Prod.fst h
  rw [fineSite_injective N (add_right_cancel he)]

/-- Actual first-link origins have odd coordinates; the second-link
origin in its own direction has even coordinate (including wrap to 0).
A first link can never be a second link. -/
theorem first_ne_second (e f : CoarseLink N) : firstLink N e ≠ secondLink N f := by
  rcases e with ⟨x,i⟩
  rcases f with ⟨y,j⟩
  intro h
  have hh : i=j := congrArg Prod.snd h
  subst j
  have hl := congrFun (congrArg Prod.fst h) i
  change Paper.fineSite x i=Paper.fineSite y i+Paper.unitStep (N:=N*2) i i at hl
  unfold Paper.fineSite Paper.unitStep at hl
  simp only [Pi.single_eq_same] at hl
  have he : ((2*((x i).val:ℤ)+1:ℤ):ZMod (N*2:ℕ+).val) =
      ((2*((y i).val:ℤ)+2:ℤ):ZMod (N*2:ℕ+).val) := by
    simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat] 
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hl
    simpa only [Int.cast_one,Nat.cast_one,add_assoc,one_add_one_eq_two] using hl
  obtain ⟨k,hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp he
  change 2*((y i).val:ℤ)+2-(2*((x i).val:ℤ)+1) = (N.val:ℤ)*2*k at hk
  have hz : (2:ℤ) ∣ 2*((y i).val:ℤ)+2-(2*((x i).val:ℤ)+1) := by
    refine ⟨(N.val:ℤ)*k,?_⟩
    rw [hk]
    ring
  omega

def SecondRange := Set.range (secondLink N)
abbrev RIndex := {e : FineLink N // ¬ e∈SecondRange N}
abbrev RField := RIndex N → Paper.SU2

def heldFirst (e : CoarseLink N) : RIndex N :=
  ⟨firstLink N e,by
    rintro ⟨f,hf⟩
    exact first_ne_second N e f hf.symm⟩

def secondEquiv : CoarseLink N ≃ SecondRange N :=
  Equiv.ofInjective (secondLink N) (secondLink_injective N)

end
end Step17Source.Occupied.HardTwo

#print axioms Step17Source.Occupied.HardTwo.fineSite_val
#print axioms Step17Source.Occupied.HardTwo.fineSite_injective
#print axioms Step17Source.Occupied.HardTwo.firstLink_injective
#print axioms Step17Source.Occupied.HardTwo.secondLink_injective
#print axioms Step17Source.Occupied.HardTwo.first_ne_second
