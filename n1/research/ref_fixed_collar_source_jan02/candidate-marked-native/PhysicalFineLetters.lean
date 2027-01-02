import ReferenceFinePolynomial
import FixedLiteralMark
import PairedReferenceFilled
import YM.CF.Continuum.Algebra
set_option autoImplicit false
noncomputable section
namespace Paper.PhysicalFineLetters
open YM.CF YM.CF.Fock YM.CF.Reed YM.CF.Window YM.CF.Spire YM.CF.Tulip YM.CF.Lat
open Step17Source.Occupied.Native Step17Source.Occupied.NativePair
open XuGap.ActualU2PairParticleHole
open Matrix Complex Finset
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder InnerProductSpace BigOperators
attribute [local instance] opCStarAlgebra
attribute [local instance] YM.CF.Fock.NativeExteriorBridge.pairSlotOrder
variable (N : ℕ+)
abbrev I (N : ℕ+) := PairSlot (pairCount N.val)
open YM.CF.Fock.NativeReferenceBra

def e (N : ℕ+) : I N ≃ Single N := OldPairedPort.pairToTrue N

def good0 (i : I N) : FC (Single N) :=
  if nativePlus N.val i.1 then pairSign i.2 • put (e N (partner i)) else takeF (e N i)
def goodPhys (i : I N) : FC (Single N) := twist (quantU (FixedLiteralMark.T N)) (good0 N i)

/-- Actual plus membership under the old paired/native physical
relabeling, before the separate color and seam transport. -/
lemma plus_membership (i : I N) :
    e N i∈Tset N ↔ nativePlus N.val i.1=true := by
  have h := PairedReferenceFilled.literal_ref_port N
  rw [PairedReferenceFilled.plus_pair_projection,ActualMarkedReceiver.literalPlus_port,touchP] at h
  have hd := congrArg (fun A : Op (Single N)=>A (e N i) (e N i)) h
  simp only [e,portW,Matrix.submatrix_apply,Equiv.symm_apply_apply,cutM,Matrix.diagonal_apply_eq] at hd
  by_cases hp : nativePlus N.val i.1=true <;> by_cases ht:e N i∈Tset N <;>
    simp_all [plusSet]

/-- The physical pair partner changes only the two internal spin
components, never the physical site. Includes the actual old all-axis
shift, not a newly chosen site convention. -/
lemma partner_site (i : I N) : (e N (partner i)).1.1=(e N i).1.1 := by
  rcases i with ⟨a,b⟩
  obtain ⟨⟨s,c⟩,rfl⟩ := (finProdFinEquiv (m:=Vcount N.val) (n:=6)).surjective a
  unfold e OldPairedPort.pairToTrue pairToSlot partner PhysicalPort.sameSlot
  simp [Equiv.trans_apply,Equiv.prodCongr_apply,Equiv.prodAssoc_apply]

/-- The combined physical donor change is block local in site AND
spin; the seam is a scalar site diagonal, the other factor a color
unitary. This gives exact support after conjugation. -/
lemma T_site_spin (hn : 1<N.val) (i j : Single N)
    (h : (FixedLiteralMark.T N).val j i≠0) : j.1=i.1 := by
  unfold FixedLiteralMark.T NativeBorderRead.borderCombined at h
  have hd := NativeBorderRead.fringePort_diagonal (N:=N) hn
  change ((NativeBorderRead.fringePort N).val * (PhysicalPort.colorU N).val) j i ≠0 at h
  rw [hd,Matrix.diagonal_mul,ActualMarkedReceiver.colorPort_entry] at h
  by_contra he
  simp [he] at h

lemma T_plus (hn : 1<N.val) (i j : Single N) (h : (FixedLiteralMark.T N).val j i≠0) :
    j∈Tset N ↔ i∈Tset N := by
  have hji := T_site_spin N hn i j h
  unfold Tset
  simp [mem_preimage,upperP,helix,congrArg Prod.snd hji]

/-- Both possible physical good-letter types are carried by exact
unitary conjugation on Fock. The finite expansion is only within the
same site and chirality. -/
lemma rotated_put_fine (hn : 1<N.val) (M : Finset (Site N)) (i : Single N)
    (hi : i∈Tset N) (hm : i.1.1∈M) :
    Fine (Tset N) (matterSet N M) true
      (twist (quantU (FixedLiteralMark.T N)) (put i)) := by
  rw [←create_put,twist_create,create_def]
  apply Fine.sumF
  intro j _
  rw [basis_act]
  by_cases hz : (FixedLiteralMark.T N).val j i=0
  · rw [hz,zero_smul]; exact Fine.empty _
  · have hp := (T_plus N hn i j hz).2 hi
    have hj : j∈matterSet N M := (mem_matterSet M j).2 (by rw [congrArg Prod.fst (T_site_spin N hn i j hz)];exact hm)
    have hseed := Fine.seed (s:=Tset N) j hj
    rw [show (think (Tset N)).term j=put j from if_pos hp] at hseed
    exact hseed.scale _

lemma rotated_take_fine (hn : 1<N.val) (M : Finset (Site N)) (i : Single N)
    (hi : i∉Tset N) (hm : i.1.1∈M) :
    Fine (Tset N) (matterSet N M) true
      (twist (quantU (FixedLiteralMark.T N)) (takeF i)) := by
  rw [←remove_take,twist_remove,remove_def]
  apply Fine.sumF
  intro j _
  rw [basis_act]
  by_cases hz : (FixedLiteralMark.T N).val j i=0
  · rw [hz,star_zero,zero_smul]; exact Fine.empty _
  · have hp : j∉Tset N := fun h=>hi ((T_plus N hn i j hz).1 h)
    have hj : j∈matterSet N M := (mem_matterSet M j).2 (by rw [congrArg Prod.fst (T_site_spin N hn i j hz)];exact hm)
    have hseed := Fine.seed (s:=Tset N) j hj
    rw [show (think (Tset N)).term j= -takeF j from if_neg hp] at hseed
    have ht : Fine (Tset N) (matterSet N M) true (takeF j) := by simpa using hseed.scale (-1)
    exact ht.scale _

lemma goodPhys_fine (hn : 1<N.val) (M : Finset (Site N)) (i : I N) (hi : (e N i).1.1∈M) :
    Fine (Tset N) (matterSet N M) true (goodPhys N i) := by
  unfold goodPhys good0
  by_cases h : nativePlus N.val i.1=true
  · rw [if_pos h,twist_scalar]
    exact (rotated_put_fine N hn M (e N (partner i)) ((plus_membership N (partner i)).2 h)
      (by rw [partner_site N i];exact hi)).scale _
  · rw [if_neg h]
    exact rotated_take_fine N hn M (e N i) (fun hp=>h ((plus_membership N i).1 hp)) hi

lemma goodPhys_norm (i : I N) : ‖goodPhys N i‖≤1 := by
  unfold goodPhys; rw [twist_norm]
  unfold good0; split_ifs
  · rw [norm_smul]; have h : ‖pairSign i.2‖=1 := by rcases i with ⟨a,b⟩;fin_cases b <;> simp [pairSign]
    rw [h,one_mul];exact ReferenceFinePolynomial.put_norm_le _
  · rw [norm_star];exact ReferenceFinePolynomial.put_norm_le _

end Paper.PhysicalFineLetters

namespace Paper.PhysicalFineLetters
open YM.CF YM.CF.Fock YM.CF.Reed YM.CF.Window YM.CF.Spire YM.CF.Tulip YM.CF.Lat
open Step17Source.Occupied.Native Step17Source.Occupied.NativePair
open XuGap.ActualU2PairParticleHole
open Matrix Complex Finset
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder InnerProductSpace BigOperators
attribute [local instance] opCStarAlgebra
attribute [local instance] YM.CF.Fock.NativeExteriorBridge.pairSlotOrder
variable (N : ℕ+)

/-- A linear isometry for the entire paired→literal→native Fock
coordinate transport. Same finite dimension gives surjectivity, so
bra identities on transported kets are genuinely all-state. -/
def transport (N : ℕ+) : Wave (I N) →ₗᵢ[ℂ] Phys N where
  toLinearMap := (acts (quantU (FixedLiteralMark.T N)).val).toLinearMap.comp
    (OldPairedPort.cartsIsometry (e N)).toLinearMap
  norm_map' x := by change ‖acts (quantU (FixedLiteralMark.T N)).val (cartsL (e N) x)‖=‖x‖
    rw [act_unit_norm,carts_n]

lemma transport_surjective : Function.Surjective (transport N) := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [finrank_euclideanSpace,finrank_euclideanSpace];
        exact Fintype.card_congr (Equiv.finsetCongr (e N)))).mp
  exact (transport N).injective

lemma transport_good (i : I N) (x : Wave (I N)) :
    transport N (acts (ReferenceFineWick.good (nativePlus N.val) i) x) =
       acts (goodPhys N i) (transport N x) := by
  have h0 : cartsL (e N) (acts (ReferenceFineWick.good (nativePlus N.val) i) x)=
      acts (good0 N i) (cartsL (e N) x) := by
    unfold ReferenceFineWick.good good0
    split_ifs
    · rw [act_smul,map_smul,OldPairedPort.carts_create,act_smul]
    · exact OldPairedPort.carts_remove _ _ _
  change acts (quantU (FixedLiteralMark.T N)).val (cartsL (e N) _) =
    acts (twist (quantU (FixedLiteralMark.T N)) (good0 N i))
      (acts (quantU (FixedLiteralMark.T N)).val (cartsL (e N) x))
  rw [h0,twist_formula,←act_mul,←act_mul,Matrix.mul_assoc,
    (quantU (FixedLiteralMark.T N)).property.1,Matrix.mul_one]

/-- Direct physical sum over old paired coordinate rows, NOT an ℓ1
invariance assumption for the nontrivial unitary rotation. -/
def physicalGoodLinear : (I N→ℂ)→ₗ[ℂ] FC (Single N) where
  toFun v:=∑ i,v i • goodPhys N i
  map_add' v w:=by simp [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' c v:=by simp [Pi.smul_apply,smul_eq_mul,smul_smul,Finset.smul_sum]

lemma transport_goodLinear (v : I N→ℂ) (x : Wave (I N)) :
    transport N (acts (ReferenceFineWick.goodLinear (nativePlus N.val) v) x) =
    acts (physicalGoodLinear N v) (transport N x) := by
  unfold ReferenceFineWick.goodLinear physicalGoodLinear
  simp only [LinearMap.coe_mk,AddHom.coe_mk,act_sum,act_smul,map_sum,map_smul,transport_good]

lemma physical_good_square (v : I N→ℂ) : physicalGoodLinear N v*physicalGoodLinear N v=0 := by
  apply op_columns
  intro s
  obtain ⟨x,hx⟩:=transport_surjective N (basisKet s)
  rw [←hx,act_mul,←transport_goodLinear N v,←transport_goodLinear N v,
    ←act_mul,ReferenceFineWick.goodLinear_square,act_zero,map_zero,act_zero]

def physicalGoodAlg : ExteriorAlgebra ℂ (I N→ℂ)→ₐ[ℂ] FC (Single N) :=
  ExteriorAlgebra.lift ℂ ⟨physicalGoodLinear N,physical_good_square N⟩

lemma goodAlg_transport (F : ExteriorAlgebra ℂ (I N→ℂ)) (x : Wave (I N)) :
    transport N (acts (ReferenceFineWick.goodAlg (nativePlus N.val) F) x) =
      acts (physicalGoodAlg N F) (transport N x) := by
  induction F generalizing x using CliffordAlgebra.left_induction with
  | algebraMap c=>simp [AlgHom.commutes,Algebra.algebraMap_eq_smul_one,act_smul,act_one]
  | add F G hF hG=>simp only [map_add,act_add,hF,hG]
  | ι_mul F v hF=>
    rw [map_mul,act_mul,map_mul,act_mul]
    unfold ReferenceFineWick.goodAlg physicalGoodAlg
    rw [ExteriorAlgebra.lift_ι_apply,ExteriorAlgebra.lift_ι_apply,transport_goodLinear]
    exact congrArg (acts (physicalGoodLinear N v)) (hF _)

/-- The same finite contact polynomial, now evaluated with physical
native good letters. Support in M is the site support at their true
post-shift coordinate, not the old kernel index. -/
lemma physicalGood_word_fine (hn : 1<N.val) (M : Finset (Site N)) (w : List (I N))
    (h : ∀ i∈w,(e N i).1.1∈M) :
    Fine (Tset N) (matterSet N M) (decide (w.length%2=1))
      (physicalGoodAlg N (ReferenceFineWick.exWord w)) := by
  induction w with
  | nil => simpa [ReferenceFineWick.exWord] using (Fine.one (s:=Tset N) (t:=matterSet N M))
  | cons i w ih=>
    have hi := goodPhys_fine N hn M i (h i List.mem_cons_self)
    have hw := ih (fun j hj=>h j (List.mem_cons_of_mem _ hj))
    change Fine _ _ _ (physicalGoodAlg N (ExteriorAlgebra.ι ℂ (basisVec i)*ReferenceFineWick.exWord w))
    rw [map_mul,show physicalGoodAlg N (ExteriorAlgebra.ι ℂ (basisVec i))=goodPhys N i by
      unfold physicalGoodAlg; rw [ExteriorAlgebra.lift_ι_apply]
      unfold physicalGoodLinear basisVec
      rw [Finset.sum_eq_single i] <;> simp [Pi.single_apply,Ne.symm]]
    convert hi.grow hw using 1
    simp only [List.length_cons,Bool.true_xor]
    omega

end Paper.PhysicalFineLetters
