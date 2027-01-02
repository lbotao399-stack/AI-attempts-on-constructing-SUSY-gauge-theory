import Su2Joint.TaggedFiber

/-! Insertion of odd source rows in the specified left order. Every source factor is even and nilpotent after subtracting its unit term. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Joint
open XuGap.Su2Construction.Block
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

open CliffordAlgebra
variable {I J : Type} [DecidableEq J]

def insertionFactor (f : J → Test I) (j : J) : Bra (I ⊕ J) :=
  1 + gen (tagRows I J (Pi.single j 1)) * gen (physicalRows I J (f j))

def generate (f : J → Test I) (L : List J) :=
  (L.map (insertionFactor f)).prod

theorem generate_cons (f : J → Test I) (j : J) (L : List J) :
    generate f (j::L) = insertionFactor f j * generate f L := by simp [generate]

theorem even_factor (f : J → Test I) (j : J) :
    involute (insertionFactor f j) = insertionFactor f j := by
  simp only [insertionFactor,map_add,map_one,gen,map_mul,involute_ι,neg_mul_neg]

theorem even_generate (f : J → Test I) (L : List J) :
    involute (generate f L) = generate f L := by
  induction L with
  | nil => simp [generate]
  | cons j L ih => rw [generate_cons,map_mul,even_factor,ih]

theorem generator_slide (p : Bra I) (hp : involute p = p) (u : Test I) :
    p * gen u = gen u * p := by
  have h (q : Bra I) : q * gen u = gen u * involute q := by
    induction q using CliffordAlgebra.left_induction with
    | algebraMap z => rw [AlgHom.commutes]; exact Algebra.commutes _ _
    | add a b ha hb => rw [add_mul,ha,hb,map_add,mul_add]
    | ι_mul a v ha =>
      have he : gen v * gen u = -(gen u * gen v) :=
        eq_neg_iff_add_eq_zero.mpr (ExteriorAlgebra.ι_add_mul_swap _ _)
      change gen v * a * gen u = gen u * involute (gen v * a)
      rw [mul_assoc,ha,← mul_assoc,he,neg_mul,mul_assoc,map_mul,
        show involute (gen v) = -gen v from involute_ι _,neg_mul,mul_neg]
  exact (h _).trans (by rw [hp])

theorem factor_hit (f : J → Test I) (i j : J) :
    contractLeft (LinearMap.proj (Sum.inr i)) (insertionFactor f j) =
      if i = j then gen (physicalRows I J (f j)) else 0 := by
  have hz : contractLeft (LinearMap.proj (Sum.inr i)) (gen (physicalRows I J (f j))) = 0 := by
    rw [gen,contractLeft_ι]
    exact map_zero (algebraMap ℂ (Bra _))
  rw [insertionFactor,map_add,contractLeft_one,zero_add,gen,contractLeft_ι_mul,hz,mul_zero,sub_zero]
  change ((Pi.single j 1 : Test J) i) • _ = _
  simp only [Pi.single_apply,ite_smul,one_smul,zero_smul]

theorem factor_repeat (f : J → Test I) (j : J) :
    gen (physicalRows I J (f j)) * insertionFactor f j = gen (physicalRows I J (f j)) := by
  rw [← generator_slide _ (even_factor f j),insertionFactor,add_mul,one_mul,mul_assoc,
    gen,gen,ExteriorAlgebra.ι_sq_zero,mul_zero,add_zero]

end XuGap.Su2Construction.Joint
end
