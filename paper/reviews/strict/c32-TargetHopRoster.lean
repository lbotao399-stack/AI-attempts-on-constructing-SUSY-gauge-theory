import Paper.Step03
import TargetHaarPair
import Mathlib.Tactic

namespace Paper
open MeasureTheory
noncomputable section
variable {N : ℕ+}

lemma targetFineSite_val (x : Lattice N) (i : Fin 4) :
    (fineSite x i).val = 2 * (x i).val + 1 := by
  unfold fineSite
  apply ZMod.val_natCast_of_lt
  have hx := ZMod.val_lt (x i)
  change 2 * (x i).val + 1 < N.val * 2
  omega

lemma targetFineSite_injective : Function.Injective (fineSite (N := N)) := by
  intro x y h
  funext i
  have hi := congrArg ZMod.val (congrFun h i)
  rw [targetFineSite_val, targetFineSite_val] at hi
  exact ZMod.val_injective _ (by omega)

lemma targetFineSite_odd (x : Lattice N) (i : Fin 4) :
    (fineSite x i).val % 2 = 1 := by rw [targetFineSite_val]; omega

lemma targetFineSite_shift_even (x : Lattice N) (i : Fin 4) :
    ((fineSite x + unitStep (N := N*2) i : Lattice (N*2)) i).val % 2 = 0 := by
  simp only [Pi.add_apply, unitStep, Pi.single_eq_same, fineSite]
  have hc : ((↑(2 * (x i).val + 1) : ZMod (N*2 : ℕ+).val) + 1) =
      ((2 * (x i).val + 1 + 1 : ℕ) : ZMod (N*2 : ℕ+).val) := by
    simp only [Nat.cast_add, Nat.cast_one]
  rw [hc, ZMod.val_natCast]
  change ((2 * (x i).val + 1 + 1) % (N.val * 2)) % 2 = 0
  rw [Nat.mod_mod_of_dvd _ (dvd_mul_left 2 N.val)]
  omega

/-- Literal pair roster of actual two-hop fermion links. -/
def targetHopLink (e : (Lattice N × Fin 4) × Fin 2) : Lattice (N*2) × Fin 4 :=
  ((if e.2 = 0 then fineSite e.1.1 else fineSite e.1.1 + unitStep e.1.2), e.1.2)

lemma targetHopLink_zero (e : Lattice N × Fin 4) :
    targetHopLink (e, 0) = (fineSite e.1, e.2) := by simp [targetHopLink]

lemma targetHopLink_one (e : Lattice N × Fin 4) :
    targetHopLink (e, 1) = (fineSite e.1 + unitStep e.2, e.2) := by simp [targetHopLink]

theorem targetHopLink_injective : Function.Injective (targetHopLink (N := N)) := by
  rintro ⟨⟨x, i⟩, a⟩ ⟨⟨y,j⟩,b⟩ h
  have hij : i = j := congrArg Prod.snd h
  subst j
  fin_cases a <;> fin_cases b
  · have hxy : fineSite x = fineSite y := congrArg Prod.fst h
    rw [targetFineSite_injective hxy]
  · have hxy : fineSite x = fineSite y + unitStep i := congrArg Prod.fst h
    have hv := congrArg (fun s : Lattice (N*2) => (s i).val % 2) hxy
    rw [targetFineSite_odd, targetFineSite_shift_even] at hv
    omega
  · have hxy : fineSite x + unitStep i = fineSite y := congrArg Prod.fst h
    have hv := congrArg (fun s : Lattice (N*2) => (s i).val % 2) hxy
    rw [targetFineSite_shift_even, targetFineSite_odd] at hv
    omega
  · have hxy : fineSite x + unitStep i = fineSite y + unitStep i := congrArg Prod.fst h
    have hxy' : fineSite x = fineSite y := add_right_cancel hxy
    rw [targetFineSite_injective hxy']

theorem targetHopLink_fermionLinks (U : GaugeField (N*2)) (e : Lattice N × Fin 4) :
    fermionLinks U e = U (targetHopLink (e,0)) * U (targetHopLink (e,1)) := by
  rw [targetHopLink_zero, targetHopLink_one]
  rfl

theorem targetHopPairFamilies_preserving {ι : Type*} [Fintype ι] :
    MeasurePreserving (fun (u : ι → SU2 × SU2) i => targetHopPair (u i))
      (Measure.pi fun _ : ι => haar.prod haar) (Measure.pi fun _ : ι => haar.prod haar) :=
  measurePreserving_pi _ _ fun _ => targetHopPair_preserves

end
#print axioms targetFineSite_val
#print axioms targetFineSite_injective
#print axioms targetFineSite_odd
#print axioms targetFineSite_shift_even
#print axioms targetHopLink_injective
#print axioms targetHopLink_fermionLinks
#print axioms targetHopPairFamilies_preserving
end Paper
