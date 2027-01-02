import PhysicalFineLetters
import ActualFilledKet
import FixedLiteralCompleteRead
set_option autoImplicit false
noncomputable section
namespace Paper.PhysicalFineNormalRead
open YM.CF YM.CF.Fock YM.CF.Reed YM.CF.Window YM.CF.Spire YM.CF.Tulip YM.CF.Lat YM.CF.Dial
open Step17Source.Occupied.Native Step17Source.Occupied.NativePair
open XuGap.ActualU2PairParticleHole XuGap.ActualU2FieldExteriorRepresentation
open YM.CF.Fock.NativeExteriorBridge YM.CF.Fock.NativeReferenceBra YM.CF.Fock.NativeExteriorBasis
open Matrix Complex Finset
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace BigOperators
attribute [local instance] opCStarAlgebra
attribute [local instance] pairSlotOrder
variable (N : ℕ+)
abbrev I (N : ℕ+) := PairSlot (pairCount N.val)
open PhysicalFineLetters

def literalPair (N : ℕ+) : I N ≃ Component N := (e N).trans (PhysicalPort.sameSlot N)
def pairRow (N : ℕ+) : (Component N→ℂ)→ₗ[ℂ] (I N→ℂ) where
  toFun v i:=v (literalPair N i)
  map_add' _ _:=rfl
  map_smul' _ _:=rfl
def literalToPair (N : ℕ+) : Grassmann N→ₐ[ℂ] ExteriorAlgebra ℂ (I N→ℂ) :=
  ExteriorAlgebra.map (pairRow N)

/-- The native local Fine operator representing a literal exterior
mark at the fixed reference bra, not equal to the raw operator on
all bras. It is evaluated in the physical native coordinates. -/
def fineMark (F : Grassmann N) : FC (Single N) :=
  physicalGoodAlg N (ReferenceFineWick.normal (nativePlus N.val) (literalToPair N F))

lemma literalToPair_gen (i : Component N) :
    literalToPair N (gluino i) = ExteriorAlgebra.ι ℂ (basisVec ((literalPair N).symm i)) := by
  unfold gluino literalToPair
  rw [ExteriorAlgebra.map_apply_ι]
  congr 1
  funext j
  simp [pairRow,basisVec,Pi.single_apply,eq_comm]

/-- Exact physical unitary/slot transport of the paired reference
vector itself, for any physical even side, with fixed donor. -/
lemma transport_reference (hn : 1<N.val) :
    transport N (basisKet (plusSet (nativePlus N.val)))=mateK N := by
  rw [←PairedReferenceFilled.paired_ref_eq N]
  let P₀ := OldPairedPort.pairMatrixNative N (chirPlus N)
  let D := PairedRawAlgebraBridge.donor N
  have hP : IsStarProjection P₀ := by unfold P₀; rw [PairedReferenceFilled.plus_pair_projection]; exact cutM_idp _
  change acts (quantU (FixedLiteralMark.T N)).val (cartsL (e N) (filled P₀ D)) = _
  rw [←relabelF (e N) (PairedRawAlgebraBridge.donor_skew N) hP]
  have hP₀ := PairedReferenceFilled.literal_ref_port N
  have hD := OldPairedPort.port_J N
  change portW (e N) P₀=PhysicalPort.targetPort (ActualMarkedReceiver.literalPlus N) at hP₀
  change portW (e N) D=FixedLiteralMark.J N at hD
  rw [hP₀,hD,←filled_twist,ActualMarkedReceiver.actual_unit_plus N hn]
  let v : Stun N := fun _=> Classical.choice (inferInstance : Nonempty Cube.Ballot)
  have hv : FixedLiteralMark.C N=spotC (hook v ∘ node) := NativeBorderRead.actual_donor (hook v ∘ node)
  change filled (tickA N) (FixedLiteralMark.C N)=_
  rw [hv]
  exact Dial.constB _ (fun _=>hookN ..)

/-- A single literal exterior generator is first transported by the
old pair equivalence and then by the exact physical color/seam
unitary. This is a raw identity, separate from Fine normal order. -/
lemma transport_raw_gen (i : Component N) (x : Wave (I N)) :
    transport N (acts (RawSource.raw (PairedRawAlgebraBridge.donor N) ((literalPair N).symm i)) x) =
      acts (FixedLiteralMark.rawMap N (gluino i)) (transport N x) := by
  let j := (literalPair N).symm i
  have h0 := OldPairedPort.carts_raw (e N) (PairedRawAlgebraBridge.donor N) j x
  change acts (quantU (FixedLiteralMark.T N)).val (cartsL (e N) _) = _
  rw [h0,show portW (e N) (PairedRawAlgebraBridge.donor N)=FixedLiteralMark.J N from OldPairedPort.port_J N]
  rw [←FixedLiteralMark.rawMap_transport N]
  change _ = acts (twist (quantU (FixedLiteralMark.T N))
    (RawExteriorMap.rawAlgebra (FixedLiteralMark.J N) (FixedLiteralMark.J_skew N)
      (LiteralSlotSubstitution.slotSubst N (gen i)))) (acts (quantU (FixedLiteralMark.T N)).val (cartsL (e N) x))
  rw [LiteralSlotSubstitution.slot_gen,RawExteriorMap.rawAlgebra_gen]
  have hj : e N j=(PhysicalPort.sameSlot N).symm i := by
    simp [j,literalPair]
  rw [hj,twist_formula,←act_mul,←act_mul,Matrix.mul_assoc,
    (quantU (FixedLiteralMark.T N)).property.1,Matrix.mul_one]

/-- Raw linear maps intertwine for arbitrary literal exterior mark.
Use coordinate linear extension first, then Clifford left induction. -/
lemma transport_raw (F : Grassmann N) (x : Wave (I N)) :
    transport N (acts (RawExteriorMap.rawAlgebra (PairedRawAlgebraBridge.donor N)
      (PairedRawAlgebraBridge.donor_skew N) (literalToPair N F)) x) =
    acts (FixedLiteralMark.rawMap N F) (transport N x) := by
  induction F generalizing x using CliffordAlgebra.left_induction with
  | algebraMap c => simp [AlgHom.commutes,Algebra.algebraMap_eq_smul_one,act_smul,act_one]
  | add F G hF hG=>simp only [map_add,act_add,hF,hG]
  | ι_mul F v hF=>
    rw [map_mul,map_mul,act_mul,map_mul,act_mul,hF]
    have hv : v=∑ i,v i • Pi.single i (1:ℂ) := by funext j; simp [Pi.single_apply]
    nth_rw 1 [hv]; nth_rw 2 [hv]
    simp only [map_sum,map_smul,act_sum,act_smul]
    apply Finset.sum_congr rfl
    intro i _
    rw [literalToPair_gen]
    change transport N (acts (RawExteriorMap.rawAlgebra _ _ (gen ((literalPair N).symm i))) _) = _
    rw [RawExteriorMap.rawAlgebra_gen]
    simpa [gluino] using transport_raw_gen N i _

/-- MAIN all-state bra equality: arbitrary physical ket, not only the
selected density. The operator on the right is a Fine normal-order
representation, not the same raw operator as on the left. -/
theorem read_fine_all_state (hn : 1<N.val) (F : Grassmann N) (z : Phys N) :
    FixedLiteralMark.read N F z = inner ℂ (mateK N) (acts (fineMark N F) z) := by
  obtain ⟨x,rfl⟩:=transport_surjective N z
  obtain ⟨y,hy⟩:=(exteriorEquiv (n:=I N)).surjective x
  have hy' : exteriorToWave y=x := by rw [←equiv_is_wave]; exact hy
  subst x
  rw [FixedLiteralMark.read_apply,←transport_raw N,←transport_reference N hn,
    (transport N).inner_map_map,←PairedRawAlgebraBridge.wave_field N]
  have h := ReferenceFineWick.bra_normal_wave (nativePlus N.val) (nativePlusEquiv N.val) (literalToPair N F) y
  rw [h,ReferenceFineWick.wave_good_alg]
  rw [fineMark,←goodAlg_transport, (transport N).inner_map_map]
  rfl

end Paper.PhysicalFineNormalRead

namespace Paper.PhysicalFineNormalRead
open YM.CF YM.CF.Fock YM.CF.Reed YM.CF.Window YM.CF.Spire YM.CF.Tulip YM.CF.Lat YM.CF.Dial
open Step17Source.Occupied.Native Step17Source.Occupied.NativePair
open XuGap.ActualU2PairParticleHole XuGap.ActualU2FieldExteriorRepresentation
open YM.CF.Fock.NativeExteriorBridge YM.CF.Fock.NativeReferenceBra YM.CF.Fock.NativeExteriorBasis
open PhysicalFineLetters ReferenceFinePolynomial ReferenceFineWick
open Matrix Complex Finset
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace BigOperators
attribute [local instance] opCStarAlgebra
attribute [local instance] pairSlotOrder
variable (N : ℕ+)

/-- Linear in the literal Grassmann mark. The normal map is explicitly
only linear, not a homomorphism. -/
def fineLinear : Grassmann N→ₗ[ℂ] FC (Single N) where
  toFun := fineMark N
  map_add' F G:=by unfold fineMark ReferenceFineWick.normal; simp
  map_smul' c F:=by unfold fineMark ReferenceFineWick.normal; simp

def literalWord (w : List (Component N)) : Grassmann N := (w.map gluino).prod

lemma literalToPair_word (w : List (Component N)) :
    literalToPair N (literalWord N w)=exWord (w.map (literalPair N).symm) := by
  induction w with
  | nil=>simp [literalWord,exWord]
  | cons i w ih=>simp [literalWord,exWord,literalToPair_gen,ih]

lemma physical_word_norm (w : List (I N)) : ‖physicalGoodAlg N (exWord w)‖≤1 := by
  induction w with
  | nil=>simp [exWord]
  | cons i w ih=>
    change ‖physicalGoodAlg N (ExteriorAlgebra.ι ℂ (basisVec i)*exWord w)‖≤1
    rw [map_mul,show physicalGoodAlg N (ExteriorAlgebra.ι ℂ (basisVec i))=goodPhys N i by
      unfold physicalGoodAlg;rw [ExteriorAlgebra.lift_ι_apply]
      unfold physicalGoodLinear basisVec
      rw [Finset.sum_eq_single i] <;> simp [Pi.single_apply,Ne.symm]]
    exact (norm_mul_le _ _).trans (by simpa using mul_le_mul (goodPhys_norm N i) ih (norm_nonneg _) (by norm_num : 0≤(1:ℝ)))

lemma physical_poly_norm (P : ReferenceFinePolynomial.Polynomial (pairCount N.val)) :
    ‖physicalGoodAlg N (ReferenceFinePolynomial.ext P)‖≤ReferenceFinePolynomial.weight P := by
  induction P with
  | nil=>simp [ReferenceFinePolynomial.ext,ReferenceFinePolynomial.weight]
  | cons t P ih=>
    change ‖physicalGoodAlg N (t.1 • exWord t.2+ReferenceFinePolynomial.ext P)‖≤‖t.1‖+ReferenceFinePolynomial.weight P
    rw [map_add,map_smul]
    exact (norm_add_le _ _).trans (add_le_add
      (by rw [norm_smul];exact mul_le_of_le_one_right (norm_nonneg _) (physical_word_norm N _)) ih)

/-- Actual literal coordinate word -> physical native Fine stencil,
with every contact counted. Uniform bound, no dependence on N from
Fock dimension or the color/seam unitary. -/
theorem literal_word_fine_norm (hn : 1<N.val) (M : Finset (Site N))
    (w : List (Component N)) (h : ∀ i∈w,i.1∈M) :
    Fine (Tset N) (matterSet N M) (decide (w.length%2=1))
      (fineMark N (literalWord N w)) ∧ ‖fineMark N (literalWord N w)‖≤w.length.factorial := by
  let plus:=nativePlus N.val
  let v := w.map (literalPair N).symm
  let P := normalizeRev plus v.reverse
  rw [fineMark,literalToPair_word]
  have he := normal_exact plus v.reverse
  rw [List.reverse_reverse] at he
  change ReferenceFinePolynomial.ext P=ReferenceFineWick.normal plus (exWord v) at he
  rw [←he]
  refine ⟨?_,(physical_poly_norm N P).trans (by simpa [P,v] using normal_word_weight plus v.reverse)⟩
  have hterm : ∀ t∈P,Fine (Tset N) (matterSet N M) (decide (w.length%2=1))
      (t.1 • physicalGoodAlg N (exWord t.2)) := by
    intro t ht
    have ⟨hs,hp⟩:=normal_word_support plus v.reverse t ht
    rw [List.reverse_reverse] at hs
    rw [List.length_reverse,List.length_map] at hp
    rw [←hp]
    apply Fine.scale
    apply physicalGood_word_fine N hn M t.2
    intro i hi
    obtain ⟨j,hj,heq⟩ := List.mem_map.mp (hs.subset hi)
    have hm := h j hj
    rw [←heq]
    have hh : (PhysicalPort.sameSlot N (e N ((literalPair N).symm j)))=j :=
      (literalPair N).apply_symm_apply j
    exact congrArg Prod.fst hh ▸ hm
  unfold ReferenceFinePolynomial.ext
  rw [map_list_sum]
  simp only [List.map_map,Function.comp_def,map_smul]
  induction P with
  | nil=>exact Fine.empty _
  | cons t P ih=>exact (hterm t List.mem_cons_self).add (ih (fun q hq=>hterm q (List.mem_cons_of_mem _ hq)))

end Paper.PhysicalFineNormalRead
