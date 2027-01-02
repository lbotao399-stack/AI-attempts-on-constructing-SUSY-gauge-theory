import LiteralPairedNativeRead
import PairedReferencePhase
import YM.CF.Reed.Dance
import XuGap.ActualU2ActualParticleHoleWick
import XuGap.ActualU2CenteredWickInverse
set_option autoImplicit false
noncomputable section
namespace Paper.ReferenceFineWick
open YM.CF YM.CF.Fock YM.CF.Reed YM.CF.Fock.NativeExteriorBridge YM.CF.Fock.NativeReferenceBra
open YM.CF.Fock.NativeExteriorBasis
open XuGap.ActualU2PairParticleHole XuGap.ActualU2LinearParticleHole
open XuGap.ActualU2FieldExteriorRepresentation XuGap.ActualU2ActualParticleHoleWick
open XuGap.ActualU2ReferenceBra XuGap.ActualU2CenteredWickInverse
open CliffordAlgebra Matrix Complex Finset
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace BigOperators
attribute [local instance] opCStarAlgebra
attribute [local instance] pairSlotOrder
variable {p M : ℕ} (plus : Fin p→Bool)

/-- Raw forward word -> fixed-reference good-letter polynomial.
This is a linear Wick map, NOT a multiplication-preserving map.
Reversal puts back the same forward operator order as the literal mark. -/
def normal (F : PFock p) : PFock p :=
  reverse (changeForm (contactB_zeroQuadratic plus) (reverse F))

lemma normal_bra (e : Fin M≃PlusPair plus) (F x : PFock p) :
    pairedReferenceBra plus (pairedPlusEquiv plus e) (fieldExterior plus F x)=
      pairedReferenceBra plus (pairedPlusEquiv plus e) (xExterior plus (normal plus F) x) := by
  have h := actual_pair_wick_all_degrees plus (pairedPlusEquiv plus e) (reverse F) x
  simpa [normal,reverse_reverse] using h

/-- Each X generator is exactly an allowed native reference letter,
with the *old actual pair sign*; minus chirality take is negative
of native think.term. This is never asserted for the raw generator. -/
def good (i : PairSlot p) : FC (PairSlot p) :=
  if plus i.1 then pairSign i.2 • put (partner i) else takeF i

lemma good_fine {T : Finset (PairSlot p)} (i : PairSlot p)
    (hi : i∈T) (hp : partner i∈T) : Fine (plusSet plus) T true (good plus i) := by
  unfold good
  by_cases h : plus i.1=true
  · rw [if_pos h]
    have hh : partner i∈plusSet plus := mem_filter.mpr ⟨mem_univ _,h⟩
    have hf := Fine.seed (s:=plusSet plus) (t:=T) (partner i) hp
    rw [show (think (plusSet plus)).term (partner i)=put (partner i) from if_pos hh] at hf
    exact hf.scale _
  · rw [if_neg h]
    have hh : i∉plusSet plus := fun he=>h (mem_filter.mp he).2
    have hf := Fine.seed (s:=plusSet plus) (t:=T) i hi
    rw [show (think (plusSet plus)).term i= -takeF i from if_neg hh] at hf
    simpa using hf.scale (-1)

lemma wave_good (i : PairSlot p) (F : PFock p) :
    exteriorToWave (xOp plus i F)=acts (good plus i) (exteriorToWave F) := by
  unfold xOp good
  split_ifs
  · rw [LinearMap.smul_apply,map_smul,act_smul,
      show cOp (partner i) F= creation (basisVec (partner i)) F from rfl,wave_create,
      show toKet (basisVec (partner i))=basisKet (partner i) from rfl,create_put]
  · exact wave_annihilation i F

/-- The coordinate contact is precisely the old signed chirality
and the adjacent on-site partner, so a Wick contraction deletes
rows rather than enlarging their physical support. -/
lemma contact_coordinate (i j : PairSlot p) :
    contactB plus (basisVec i) (basisVec j)=
      if j=partner i then chirSign (plus i.1)*pairSign i.2 else 0 := by
  rw [contactB_apply]
  unfold basisVec
  rw [sum_eq_single i]
  · by_cases h : j=partner i <;> simp [Pi.single_apply,h,eq_comm]
  · intro a _ ha; simp [Pi.single_apply,Ne.symm ha]
  · simp

/-- Full all-state bra equality in the original canonical paired
native model. The reference phase is fixed by the exact earlier
paired top identity, not a normalized vacuum division. -/
theorem bra_normal_wave (e : Fin M≃PlusPair plus) (F x : PFock p) :
    inner ℂ (basisKet (plusSet plus))
      (exteriorToWave (fieldExterior plus F x)) =
        inner ℂ (basisKet (plusSet plus))
          (exteriorToWave (xExterior plus (normal plus F) x)) := by
  have hphase := PairedReferencePhase.transported_reference_phase plus e
  rw [←reference_bra_receiver plus e hphase,←reference_bra_receiver plus e hphase]
  exact normal_bra plus e F x

end Paper.ReferenceFineWick

namespace Paper.ReferenceFineWick
open YM.CF YM.CF.Fock YM.CF.Reed YM.CF.Fock.NativeExteriorBridge YM.CF.Fock.NativeReferenceBra
open XuGap.ActualU2PairParticleHole XuGap.ActualU2LinearParticleHole
open XuGap.ActualU2FieldExteriorRepresentation XuGap.ActualU2ActualParticleHoleWick
open CliffordAlgebra Matrix Complex Finset
open scoped Matrix Matrix.Norms.L2Operator BigOperators InnerProductSpace
attribute [local instance] opCStarAlgebra
attribute [local instance] pairSlotOrder
variable {p : ℕ} (plus : Fin p→Bool)

def goodLinear : PVec p→ₗ[ℂ] FC (PairSlot p) where
  toFun v := ∑ i,v i • good plus i
  map_add' v w := by simp [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' c v := by simp [Pi.smul_apply,smul_eq_mul,smul_smul,Finset.smul_sum]

lemma goodLinear_fine {T : Finset (PairSlot p)} (v : PVec p)
    (h : ∀ i, v i≠0→i∈T∧partner i∈T) :
    Fine (plusSet plus) T true (goodLinear plus v) := by
  unfold goodLinear
  apply Fine.sumF
  intro i _
  by_cases hi : v i=0
  · rw [hi,zero_smul]; exact Fine.empty true
  · exact (good_fine plus i (h i hi).1 (h i hi).2).scale _

lemma goodLinear_square (v : PVec p) : goodLinear plus v*goodLinear plus v=0 := by
  have hf : Fine (plusSet plus) Finset.univ true (goodLinear plus v) :=
    goodLinear_fine plus v (fun i _=>⟨mem_univ _,mem_univ _⟩)
  have h := hf.sign_com hf
  simp only [Sector.grainB,Bool.and_true,ite_true,neg_one_smul] at h
  exact add_self_eq_zero.mp (add_eq_zero_iff_eq_neg.mpr h)

def goodAlg : PFock p→ₐ[ℂ] FC (PairSlot p) :=
  ExteriorAlgebra.lift ℂ ⟨goodLinear plus,goodLinear_square plus⟩

lemma wave_good_row (v : PVec p) (x : PFock p) :
    exteriorToWave (xLinear plus v x) = acts (goodLinear plus v) (exteriorToWave x) := by
  unfold xLinear linearOps goodLinear
  simp only [LinearMap.coe_mk,AddHom.coe_mk,LinearMap.sum_apply,LinearMap.smul_apply,
    map_sum,map_smul,act_sum,act_smul,wave_good]

lemma wave_good_alg (F x : PFock p) :
    exteriorToWave (xExterior plus F x) = acts (goodAlg plus F) (exteriorToWave x) := by
  induction F generalizing x using CliffordAlgebra.left_induction with
  | algebraMap c => simp [AlgHom.commutes,Algebra.algebraMap_eq_smul_one,act_smul,act_one]
  | add F G hF hG => simp only [map_add,LinearMap.add_apply,act_add,hF,hG]
  | ι_mul F v hF =>
    rw [map_mul,LinearMap.mul_apply,map_mul,act_mul,xExterior_generator,wave_good_row,hF]
    unfold goodAlg
    rw [ExteriorAlgebra.lift_ι_apply]
    rfl

/-- A finite ordered coordinate word; parity and support are kept
through raw-to-Fine conversion, not merely a bound on its norm. -/
def exWord (w : List (PairSlot p)) : PFock p :=
  (w.map (fun i=>ExteriorAlgebra.ι ℂ (basisVec i))).prod

lemma goodCoord (i : PairSlot p) : goodLinear plus (basisVec i)=good plus i := by
  unfold goodLinear basisVec
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_apply,Ne.symm hj]
  · simp

lemma good_word_fine (T : Finset (PairSlot p)) (w : List (PairSlot p))
    (h : ∀ i∈w,i∈T∧partner i∈T) :
    Fine (plusSet plus) T (decide (w.length%2=1)) (goodAlg plus (exWord w)) := by
  induction w with
  | nil=>simpa [exWord] using (Fine.one (s:=plusSet plus) (t:=T))
  | cons i w ih=>
    have hi := h i List.mem_cons_self
    have hw := ih (fun j hj=>h j (List.mem_cons_of_mem _ hj))
    have hseed := good_fine plus i hi.1 hi.2
    change Fine _ _ _ (goodAlg plus (ExteriorAlgebra.ι ℂ (basisVec i)*exWord w))
    rw [map_mul,show goodAlg plus (ExteriorAlgebra.ι ℂ (basisVec i))=good plus i by
      unfold goodAlg; rw [ExteriorAlgebra.lift_ι_apply]; exact goodCoord plus i]
    convert hseed.grow hw using 1
    simp only [List.length_cons,Bool.true_xor]
    omega

end Paper.ReferenceFineWick
