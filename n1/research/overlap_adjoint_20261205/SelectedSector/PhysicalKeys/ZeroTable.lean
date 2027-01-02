import PhysicalKeys.Missing
import SignedRows.TableScale

/-! The signed table is homogeneous of degree one in each occurrence, so the missing receiver test survives all matching signs. -/
namespace XuGap.PhysicalKeys
noncomputable section
open scoped BigOperators
open SignedRows RetainedPaths

open ActualWickTablePolynomial851

theorem vanishes {n : ℕ} {Y : Type} [LinearOrder Y] (O : Fin n → List Y)
    (a : Fin n → Y → ℂ) (c : Fin n → Fin n → ℂ) (y : Finset Y)
    (i : Fin n) (o : ∀ z, a i z = 0) (row : ∀ j, c i j = 0) (col : ∀ j, c j i = 0) :
    actualTableRead O a c (List.finRange n) y = 0 := by
  let d := fun j => if j = i then (0:ℂ) else 1
  have e : (fun j z => d j * a j z) = a := by
    funext j z
    by_cases h : j = i
    · subst j
      simp [d,o]
    · simp [d,h]
  have f : (fun j l => (d j*d l)*c j l) = c := by
    funext j l
    by_cases h : j = i
    · subst j
      simp [row]
    by_cases t : l = i
    · subst l
      simp [col]
    simp [d,h,t]
  have h := scale_fin O a c d y
  have zero : ∏ j, d j = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (by simp [d])
  rw [e,f,zero,zero_mul] at h
  exact h

open GroupedPaths
variable {Ω Y : Type} {N n : ℕ} {α : ℝ}
    (A : Paths Ω α (Fin N) Y) (C : Paths Ω α (Fin N) (Fin N)) (k : ℕ)
    (key : Fin n ↪ Fin N)

variable [Fintype Y] [LinearOrder Y]

def table (τ : assignment A C k key) (x : Ω) (y : Finset Y) :=
  actualTableRead (fun _ => (Finset.univ : Finset Y).toList)
    (outgoing A C k key τ x) (paired A C k key τ x) (List.finRange n) y

theorem table_zero (τ : assignment A C k key) (bad : τ ∉ Set.range (expand A C k key))
    (x : Ω) (y : Finset Y) : table A C k key τ x y = 0 := by
  obtain ⟨i,op,r,c⟩ := absent_zero A C k key τ bad x
  exact vanishes _ _ _ _ i op r c

theorem table_agrees (t : ∀ i, localLabel A C k key i) (x : Ω) (y : Finset Y) :
    table A C k key (expand A C k key t) x y =
      retained (restrictOpen A key) (restrictPair C key) k t x y := by
  have o := funext fun i => funext fun z => open_lift A C k key x i z (t i)
  have p := funext fun i => funext fun j => pair_lift A C k key x i j (t i) (t j)
  unfold table outgoing paired expand
  rw [o,p]
  rfl

end
end XuGap.PhysicalKeys
#print axioms XuGap.PhysicalKeys.vanishes
#print axioms XuGap.PhysicalKeys.table
#print axioms XuGap.PhysicalKeys.table_zero
#print axioms XuGap.PhysicalKeys.table_agrees
