import ExactContacts.JetPeriodic

/-!
# Linear insertion on the original large torus

All three expectations use the original denominator. Linearity
in a sum uses integrability of the actual products.
-/

noncomputable section
open GoT LatticeGap LatticeGap.Xi LatticeDag LatticeDag.Xi TotalJets
namespace ExactContacts.Jet

variable {tr : Trajectory} (R : Renormalization tr) (i N : ℕ)
  (u v : Xi.Word Label)

def product (w : Xi.Word Label) :=
  (w.map fun p => R.field i N p.1 p.2).prod

theorem product_good (w : Xi.Word Label) :
    product R i N w ∈ Compact.Good (tr.size i N) := by
  refine BoundsSplit.good_list _ fun x h => ?_
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp h
  exact Compact.good_field _ _ _ _ _

theorem split_A (V : Label) (f : Test) :
    corrA R i N (u ++ (V,f) :: v) =
      expect (tr.β i N) (tr.m i N)
        (product R i N u * R.field i N V f * product R i N v) := by
  unfold corrA
  congr 1
  funext U
  simp [product, Pi.list_prod_apply, mul_assoc, Function.comp_def]

theorem inside_good (V : Label) (f : Test) :
    product R i N u * R.field i N V f * product R i N v ∈ Compact.Good _ :=
  Compact.good_mul (Compact.good_mul (product_good _ _ _ _) (Compact.good_field _ _ _ _ _))
    (product_good _ _ _ _)

def large (f : Test) : Label →ₗ[ℂ] ℂ where
  toFun V := corrA R i N (u ++ (V,f) :: v)
  map_add' V W := by
    rw [split_A,split_A,split_A,Compact.field_add_left,mul_add,add_mul,
      Compact.expect_add _ _ (inside_good R i N u v V f) (inside_good R i N u v W f)]
  map_smul' c V := by
    rw [split_A,split_A,Compact.field_smul_left,mul_smul_comm,smul_mul_assoc,Compact.expect_smul]
    rfl

variable {R}

theorem large_der (r : Regular R) (μ : Fin 4) (V : Label) (f : Test) :
    large R i N u v f (D μ V) = -large R i N u v (partialT μ f) V := by
  change corrA _ _ _ _ = -corrA _ _ _ _
  rw [split_A,split_A,r.field,mul_neg,neg_mul,
    ← neg_one_smul ℂ (_ * _ * _),Compact.expect_smul,neg_one_mul]
  rfl

end ExactContacts.Jet
