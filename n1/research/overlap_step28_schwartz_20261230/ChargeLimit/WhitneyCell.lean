import Paper.Variation

/-! Coordinates on the actual doubled torus, with all 16 corners
based at the odd site. The equivalence includes the period-one seam. -/
noncomputable section
open Paper
namespace ChargeLimit.Whitney
variable {N : ℕ+} {i j k : Fin 4}

abbrev Bit := Fin 4 → Bool
def root : Bit := fun _ => false
def offset (b : Bit) : Lattice N := fun i => if b i then 1 else 0
def node (x : Lattice N) (b : Bit) := fineSite x + offset b

lemma sixteen : Fintype.card Bit = 16 := by simp [Bit]

lemma root_offset : offset (N:=N) root = 0 := by ext; simp [root,offset]

lemma at_root (x : Lattice N) : node x root = fineSite x := by
  rw [node,root_offset,add_zero]

lemma node_eq {x y : Lattice N} {b c : Bit} (h : node x b = node y c) :
    x = y ∧ b = c := by
  have hb : b = c := by
    funext i
    let e := ZMod.castHom (show 2 ∣ (N*2 : ℕ+).val from
      ⟨N.val,by simp [mul_comm]⟩) (ZMod 2)
    have parity (z : Lattice N) (d : Bit) :
        e (node z d i) = if d i then 0 else 1 := by
      have h₁ : e (offset (N:=N*2) d i) = if d i then 1 else 0 := by
        unfold offset
        split
        · exact map_one e
        exact map_zero e
      rw [node,Pi.add_apply,map_add,h₁,fineSite,map_natCast]
      push_cast
      rw [show (2:ZMod 2)=0 from rfl,zero_mul]
      split <;> decide
    have he := congrArg e (congrFun h i)
    rw [parity,parity] at he
    cases h₁ : b i <;> cases h₂ : c i <;> simp [h₁,h₂] at he ⊢
  rw [hb,node,node] at h
  exact ⟨site_injective (add_right_cancel h),hb⟩

def cells (N : ℕ+) : Lattice N × Bit ≃ Paper.Lattice (N*2) :=
  Equiv.ofBijective (fun p => node p.1 p.2)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun _ _ h =>
      Prod.ext (node_eq h).1 (node_eq h).2,by
        rw [Fintype.card_prod,sixteen]
        have he (n : ℕ+) : Fintype.card (Lattice n) = n.val ^ 4 := by simp [Paper.Lattice,ZMod.card]
        rw [he,he]; simp [mul_pow]⟩)

lemma cells_apply (x : Lattice N) (b : Bit) : cells N (x,b) = node x b := rfl

theorem sum {M : Type} [AddCommMonoid M] (f : Paper.Lattice (N*2) → M) :
    ∑ y, f y = ∑ x : Lattice N, ∑ b, f (node x b) := by
  rw [← Equiv.sum_comp (cells N) f,Fintype.sum_prod_type]
  rfl

end ChargeLimit.Whitney
