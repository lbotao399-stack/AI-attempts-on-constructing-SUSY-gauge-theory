import ChargeLimit.CubeKernel

/-! The exact input and output coordinate sets used for the six
quarter-turn equations. No colour index survives contraction. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Cube
variable {i j r s μ : Fin 4} {c : Bool}
variable {A B : Kernel}

abbrev Pair := {p : Fin 4 × Fin 4 // p.1 < p.2}
abbrev Input := Pair × Fin 4
abbrev Output := Fin 4 × Fin 2
abbrev Coeff := Matrix Output Input ℂ

theorem size_pairs : Fintype.card Pair = 6 := by decide

theorem size_input : Fintype.card Input = 24 := by
  rw [Fintype.card_prod,size_pairs,Fintype.card_fin]

theorem size_output : Fintype.card Output = 8 := by
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]

def idx (c : Bool) (a : Fin 2) : Fin 4 :=
  if c then Fin.natAdd 2 a else Fin.castAdd 2 a

def slot : Fin 4 → Fin 2 := ![0,1,0,1]

lemma side_idx (c : Bool) (a : Fin 2) : side (idx c a) = c := by
  cases c <;> fin_cases a <;> rfl

lemma slot_idx (c : Bool) (a : Fin 2) : slot (idx c a) = a := by
  cases c <;> fin_cases a <;> rfl

lemma idx_slot (i : Fin 4) : idx (side i) (slot i) = i := by
  fin_cases i <;> rfl

lemma idx_slot_of (h : side i = c) : idx c (slot i) = i := h ▸ idx_slot i

def pack (c : Bool) : Kernel →ₗ[ℂ] Coeff where
  toFun A := Matrix.of fun p q => A p.1 q.1.val.1 q.1.val.2 (idx c p.2) q.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma pack_apply (c : Bool) (A : Kernel) (μ : Fin 4) (a : Fin 2) (d : Pair) (b : Fin 4) :
    pack c A (μ,a) (d,b) = A μ d.val.1 d.val.2 (idx c a) b := rfl

structure Rows (c : Bool) (A : Kernel) : Prop where
  zero : ∀ μ r, A μ r r = 0
  skew : ∀ μ r s, A μ s r = -A μ r s
  chiral : ∀ μ r s, proj c * A μ r s = A μ r s

lemma Current.rows (h : Current c A) : Rows c A := ⟨h.zero,h.skew,h.chiral⟩

lemma support {D : Mat} (h : proj c * D = D) (hi : side i ≠ c) (j : Fin 4) :
    D i j = 0 := by
  have e := congrArg (fun M : Mat => M i j) h
  simpa only [proj,diagonal_mul,mask,if_neg hi,zero_mul] using e.symm

end ChargeLimit.Cube
