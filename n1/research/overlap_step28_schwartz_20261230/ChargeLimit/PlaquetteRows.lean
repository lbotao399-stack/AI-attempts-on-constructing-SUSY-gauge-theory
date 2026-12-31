import ChargeLimit.PlaquetteTranslate
import ChargeLimit.PlaquetteReverse

/-! The actual mixing matrix may use both orientations, the zero
diagonal and any two spin components in the specified Weyl sector. -/
noncomputable section
open Paper Matrix MeasureTheory Filter
open scoped Topology
namespace ChargeLimit.Plaquette
open Haar Contact ChargeLimit.Finite
variable {N : ℕ+} {c : SU2 → ℝ}


abbrev Mode := Face × Fin 2

def spin (upper : Bool) (i : Fin 2) : Fin 4 :=
  if upper then i.castSucc.castSucc else i.succ.succ

lemma spin_injective (s : Bool) : Function.Injective (spin s) := by
  intro i j
  cases s <;> fin_cases i <;> fin_cases j <;> decide

lemma same_spin (s : Bool) (i j : Fin 2) : Same (spin s i) (spin s j) := by
  cases s <;> fin_cases i <;> fin_cases j <;> unfold Same <;> decide

def slot (s : Bool) (t : Mode × Bool) : Paper.Field :=
  if t.2 then label t.1.1 (spin s t.1.2) else
    .strength t.1.1.val.2 t.1.1.val.1 (spin s t.1.2)

lemma slot_injective (s : Bool) : Function.Injective (slot s) := by
  rintro ⟨⟨⟨⟨i,j⟩,hij⟩,a⟩,u⟩ ⟨⟨⟨⟨k,l⟩,hkl⟩,b⟩,v⟩
  change i < j at hij
  change k < l at hkl
  cases u <;> cases v <;>
    simp only [slot,label,Bool.false_eq_true,↓reduceIte,Paper.Field.strength.injEq,
        (spin_injective s).eq_iff] <;> rintro ⟨rfl,rfl,rfl⟩
  all_goals first | rfl | exact False.elim ((asymm hij) hkl)

def Chiral (Z : MatrixZ) (l : Paper.Field) (s : Bool) : Prop :=
  ∀ m, Z l m ≠ 0 → ∃ i j a, m = .strength i j (spin s a)

def coeffs (Z : MatrixZ) (l : Paper.Field) (s : Bool) (m : Mode) : ℂ :=
  Z l (slot s (m,true)) - Z l (slot s (m,false))

variable {Z : MatrixZ} {l : Paper.Field} {s : Bool}

lemma Chiral.discard (h : Chiral Z l s) (x : Lattice N) (U : GaugeField (N*2))
    (m : Paper.Field) (hm : m ∉ Set.range (slot s)) :
    Z l m • latticeField x U m = 0 := by
  by_cases he : Z l m = 0
  · rw [he,zero_smul]
  obtain ⟨i,j,a,rfl⟩ := h m he
  rcases lt_trichotomy i j with hlt | rfl | hlt
  · exact False.elim (hm ⟨((⟨(i,j),hlt⟩,a),true),rfl⟩)
  · rw [lattice_diagonal,smul_zero]
  exact False.elim (hm ⟨((⟨(j,i),hlt⟩,a),false),rfl⟩)

theorem Chiral.expand (h : Chiral Z l s) (x : Lattice N) (U : GaugeField (N*2)) :
    Finite.mixed Z x U l =
      ∑ m, coeffs Z l s m • latticeField x U (label m.1 (spin s m.2)) := by
  unfold Finite.mixed
  rw [← Fintype.sum_of_injective (slot s) (slot_injective s) _ _ (h.discard x U)
    (fun _ => rfl),Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Fintype.sum_bool,coeffs,sub_smul,sub_eq_add_neg]
  simp only [slot,label,Bool.false_eq_true,↓reduceIte]
  rw [lattice_reverse U x m.1.val.2 m.1.val.1,smul_neg]

end ChargeLimit.Plaquette
