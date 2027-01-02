import ActualPairedCompletion
import OldPairedPort
import PairedPfPhase
set_option autoImplicit false
noncomputable section
namespace Paper.CanonicalPairFrame
open YM.CF YM.CF.Fock YM.CF.Fock.PairedPfPhase
open Step17Source.Occupied.Native Step17Source.Occupied.NativePair
open XuGap.ActualU2QuaternionicBasis XuGap.ActualU2PairParticleHole
open Matrix Complex Finset
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace BigOperators
attribute [local instance] opCStarAlgebra
attribute [local instance] YM.CF.Fock.NativeExteriorBridge.pairSlotOrder
variable (N : ℕ+)
abbrev I (N : ℕ+) := PairSlot (pairCount N.val)

def index (H : List (Euc N×Euc N)) (h : H.length=pairCount N.val) :
    I N ≃ Fin H.length×Fin 2 := Equiv.prodCongr (finCongr h.symm) (Equiv.refl _)
def w (H : List (Euc N×Euc N)) (h : H.length=pairCount N.val) (i : I N) : Euc N :=
  ActualPairedCompletion.column N H (index N H h i)
def frame (H : List (Euc N×Euc N)) (h : H.length=pairCount N.val) : Op (I N) :=
  fun i j=>pairedVec N (w N H h j) i

lemma frame_inner (H : List (Euc N×Euc N)) (h : H.length=pairCount N.val) (i j : I N) :
    (star (frame N H h)*frame N H h) i j = ⟪w N H h i,w N H h j⟫_ℂ := by
  rw [←pairedVec_dual_inner N]
  unfold frame
  simp only [Matrix.mul_apply,Matrix.star_apply,dualOf,LinearMap.coe_mk,AddHom.coe_mk,
    LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply]
  rfl

lemma frame_unit (H : List (Euc N×Euc N)) (h : H.length=pairCount N.val)
    (hH : GoodPairs (antiunitary N) (⊤ : Submodule ℂ (Euc N)) H) :
    frame N H h∈unitary (Op (I N)) := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  ext i j
  rw [frame_inner N H h]
  have ho := ActualPairedCompletion.columns_orthonormal N _ H hH
  rw [orthonormal_iff_ite] at ho
  simpa [w,Matrix.one_apply] using ho (index N H h i) (index N H h j)

def frameU (H : List (Euc N×Euc N)) (h : H.length=pairCount N.val)
    (hH : GoodPairs (antiunitary N) (⊤ : Submodule ℂ (Euc N)) H) : UNI (I N) :=
  ⟨frame N H h,frame_unit N H h hH⟩

/-- The actual J applied to a conjugate column has the adjacent pair
partner, with sign fixed by the original antiunitary. -/
lemma anti_column (H : List (Euc N×Euc N)) (h : H.length=pairCount N.val)
    (hH : GoodPairs (antiunitary N) (⊤ : Submodule ℂ (Euc N)) H) (j : I N) :
    antiunitary N (w N H h j)=(-pairSign j.2) • w N H h (partner j) := by
  rcases j with ⟨a,b⟩
  have hh := (hH.1 (H.get (finCongr h.symm a)) (List.get_mem _ _)).2.2.1
  fin_cases b
  · simp [w,index,ActualPairedCompletion.column,pairSign,partner,hh]
  · simp [w,index,ActualPairedCompletion.column,pairSign,partner,hh,antiunitary_neg,antiunitary_square]

/-- Exact matrix element of the donor congruence, using the *same*
column order. This yields the +1 internal upper-right entry. -/
lemma donor_entry (H : List (Euc N×Euc N)) (h : H.length=pairCount N.val)
    (hH : GoodPairs (antiunitary N) (⊤ : Submodule ℂ (Euc N)) H) (i j : I N) :
    congrC (star (frameU N H h hH)) (OldPairedPort.pairMatrixNative N (J N)) i j =
       ⟪w N H h i,antiunitary N (w N H h j)⟫_ℂ := by
  unfold congrC frameU OldPairedPort.pairMatrixNative
  change ((star (frame N H h))*Matrix.reindex (pairToSlot N.val).symm
    (pairToSlot N.val).symm (J N)*(star (frame N H h))ᵀ) i j = _
  rw [Matrix.mul_assoc,←pairedVec_dual_inner N]
  unfold antiunitary
  rw [pairedVec_operator N]
  simp only [Matrix.mul_apply,Matrix.star_apply,Matrix.transpose_apply,frame,
    pairNative_apply,dualOf,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.sum_apply,
    LinearMap.smul_apply,LinearMap.proj_apply,cvec_apply,pairedVec,Matrix.reindex_apply]
  -- Both sides are the same double sum, Fubini only over finite slots.
  simp only [Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  ring

lemma donor_exact (H : List (Euc N×Euc N)) (h : H.length=pairCount N.val)
    (hH : GoodPairs (antiunitary N) (⊤ : Submodule ℂ (Euc N)) H) :
    congrC (star (frameU N H h hH)) (OldPairedPort.pairMatrixNative N (J N)) =
      pairMatrix (fun _ : Fin (pairCount N.val)=>1) := by
  ext i j
  rw [donor_entry N H h hH,anti_column N H h hH,inner_smul_right]
  have ho := ActualPairedCompletion.columns_orthonormal N _ H hH
  rw [orthonormal_iff_ite] at ho
  have hh := ho (index N H h i) (index N H h (partner j))
  change ⟪w N H h i,w N H h (partner j)⟫_ℂ = _ at hh
  rw [hh]
  rcases i with ⟨a,b⟩; rcases j with ⟨c,d⟩
  fin_cases b <;> fin_cases d <;>
    by_cases he:a=c <;> simp [index,partner,pairSign,pairMatrix,he]

/-- The occupied prefix in the canonical completion. -/
def prefix (L : List (Euc N×Euc N)) : Finset (I N) :=
  Finset.univ.filter (fun i=>i.1.val<L.length)

/-- The actual old projection kills every orthogonal complement
column, by its exact self-adjointness. -/
lemma complement_killed (U : Paper.GaugeField (N*2))
    (hU : Paper.Regular (Paper.fermionLinks U))
    (x : Euc N) (hx : x∈(occupiedRange N U)ᗮ) :
    Matrix.toEuclideanLin (occupiedLinked N U) x=0 := by
  let P := Matrix.toEuclideanLin (occupiedLinked N U)
  have hself : LinearMap.adjoint P=P := by
    unfold P
    rw [←Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    exact congrArg Matrix.toEuclideanLin (occupied_projection N U hU).2
  have hmem : P (P x)∈occupiedRange N U := ⟨P x,rfl⟩
  have hz := (Submodule.mem_orthogonal _ _).1 hx (P (P x)) hmem
  have hh := LinearMap.adjoint_inner_left P x (P x)
  rw [hself] at hh
  have hinner : ⟪P x,P x⟫_ℂ=0 := hh.symm.trans hz
  exact inner_self_eq_zero.mp hinner

/-- Each column of the actual appended GoodPairs frame has exactly the
occupied eigenvalue 0 or 1, dictated by the prefix; no arbitrary
spectral permutation is allowed. -/
lemma frame_column_projection (U : Paper.GaugeField (N*2))
    (hU : Paper.Regular (Paper.fermionLinks U))
    (L K : List (Euc N×Euc N))
    (hL : GoodPairs (antiunitary N) (occupiedRange N U) L)
    (hK : GoodPairs (antiunitary N) (occupiedRange N U)ᗮ K)
    (h : (L++K).length=pairCount N.val) (j : I N) :
    Matrix.toEuclideanLin (occupiedLinked N U) (w N (L++K) h j) =
      if j∈prefix N L then w N (L++K) h j else 0 := by
  by_cases hj : j.1.val<L.length
  · have ht : (L++K).get (finCongr h.symm j.1) = L.get ⟨j.1.val,hj⟩ := by
      simp [List.get_append_left,hj]
    have hm := hL.1 (L.get ⟨j.1.val,hj⟩) (List.get_mem _ _)
    have hx : w N (L++K) h j∈occupiedRange N U := by
      unfold w ActualPairedCompletion.column index
      rw [ht]
      split_ifs
      · exact hm.1
      · exact hm.2.1
    rw [if_pos (mem_filter.mpr ⟨mem_univ _,hj⟩)]
    exact occupied_vec_fixed N U hU _ hx
  · have hjK : j.1.val-L.length<K.length := by
      have hlen : L.length+K.length=pairCount N.val := by simpa using h
      omega
    have ht : (L++K).get (finCongr h.symm j.1) = K.get ⟨j.1.val-L.length,hjK⟩ := by
      simp [List.get_append_right,hj]
    have hm := hK.1 (K.get ⟨j.1.val-L.length,hjK⟩) (List.get_mem _ _)
    have hx : w N (L++K) h j∈(occupiedRange N U)ᗮ := by
      unfold w ActualPairedCompletion.column index
      rw [ht]
      split_ifs
      · exact hm.1
      · exact hm.2.1
    rw [if_neg (fun hm=>hj (mem_filter.mp hm).2)]
    exact complement_killed N U hU _ hx

lemma frame_projection (U : Paper.GaugeField (N*2))
    (hU : Paper.Regular (Paper.fermionLinks U))
    (L K : List (Euc N×Euc N))
    (hL : GoodPairs (antiunitary N) (occupiedRange N U) L)
    (hK : GoodPairs (antiunitary N) (occupiedRange N U)ᗮ K)
    (h : (L++K).length=pairCount N.val)
    (hH : GoodPairs (antiunitary N) (⊤ : Submodule ℂ (Euc N)) (L++K)) :
    OldPairedPort.pairMatrixNative N (occupiedLinked N U) =
      twist (frameU N (L++K) h hH) (cutM (prefix N L)) := by
  let V := frameU N (L++K) h hH
  let P := OldPairedPort.pairMatrixNative N (occupiedLinked N U)
  have he : P*V.val=V.val*cutM (prefix N L) := by
    ext i j
    unfold P V frameU frame OldPairedPort.pairMatrixNative
    rw [Matrix.mul_apply, cutM, Matrix.mul_diagonal]
    have hh := congrArg (fun x => pairedVec N x i)
      (frame_column_projection N U hU L K hL hK h j)
    rw [pairedVec_operator N,pairNative_apply] at hh
    by_cases hj : j∈prefix N L <;> simpa [hj,Matrix.reindex_apply] using hh
  change P = twist V (cutM (prefix N L))
  rw [twist_formula,←he,Matrix.mul_assoc,V.property.2,mul_one]

end Paper.CanonicalPairFrame

namespace Paper.CanonicalPairFrame
open YM.CF YM.CF.Fock YM.CF.Fock.PairedPfPhase
open Step17Source.Occupied.Native Step17Source.Occupied.NativePair
open XuGap.ActualU2QuaternionicBasis XuGap.ActualU2PairParticleHole
open Matrix Complex Finset
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace BigOperators
attribute [local instance] opCStarAlgebra
attribute [local instance] YM.CF.Fock.NativeExteriorBridge.pairSlotOrder
variable (N : ℕ+)

/-- Canonical first r whole paired slots; uses the explicit lex order. -/
def prefixList (r : ℕ) (hr : r≤pairCount N.val) : List (I N×I N) :=
  List.ofFn (fun a : Fin r=>((Fin.castLE hr a,0),(Fin.castLE hr a,1)))

lemma prefixList_slots (r : ℕ) (hr : r≤pairCount N.val) :
    slots (prefixList N r hr) = Finset.univ.filter (fun i : I N=>i.1.val<r) := by
  have hmem (l : List (I N×I N)) (i : I N) :
      i∈slots l ↔ ∃ p∈l,i=p.1 ∨ i=p.2 := by
    induction l with
    | nil=>simp [slots]
    | cons p l ih=>simp only [slots,mem_insert,List.mem_cons,ih]; aesop
  ext ⟨a,b⟩
  rw [hmem]
  simp only [prefixList,List.mem_ofFn,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨p,⟨j,rfl⟩,he|he⟩ <;> simpa [←congrArg Prod.fst he] using j.isLt
  · intro ha
    let j : Fin r := ⟨a.val,ha⟩
    refine ⟨_,⟨j,rfl⟩,?_⟩
    fin_cases b <;> simp [j]

/-- All nonempty remaining canonical pairs have minimum pair index
less than every later pair. Therefore `OrderedPairs` holds for the
actual compressed native donor, with each selected upper right +1. -/
lemma ordered_prefix (r : ℕ) (hr : r≤pairCount N.val) :
    OrderedPairs (pairMatrix (fun _ : Fin (pairCount N.val)=>1))
      (prefixList N r hr) := by
  -- Prove a slightly stronger interval list fact by induction on
  -- its length, with a start index; the tail is the interval starting
  -- one later. Every later slot index is strictly above b=(a,1).
  let A := pairMatrix (fun _ : Fin (pairCount N.val)=>1)
  have hinterval : ∀ (start len : ℕ) (hh : start+len≤pairCount N.val),
      OrderedPairs A (List.ofFn (fun a : Fin len=>
        ((⟨start+a.val,by omega⟩,0),(⟨start+a.val,by omega⟩,1)))) := by
    intro start len
    induction len generalizing start with
    | zero => intro hh; simp [OrderedPairs]
    | succ len ih =>
      intro hh
      rw [List.ofFn_succ]
      simp only [OrderedPairs]
      refine ⟨?_,?_,?_,?_,?_⟩
      · change start*2+0<start*2+1; omega
      · intro i hi
        have hslot : ∀ (l : List (I N×I N)) (i : I N),
            i∈slots l→∃ p∈l,i=p.1∨i=p.2 := by
          intro l i hi; induction l with
          | nil=>simp [slots] at hi
          | cons p l ih=>simp only [slots,mem_insert] at hi; aesop
        obtain ⟨p,hp,he|he⟩:=hslot _ _ hi <;>
          obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hp <;> subst i <;>
          change start*2+1 < (start+(j.val+1))*2+_ <;> omega
      · simp [A,pairMatrix]
      · intro i hi
        have hslot : ∀ (l : List (I N×I N)) (i : I N),
            i∈slots l→∃ p∈l,i=p.1∨i=p.2 := by
          intro l i hi; induction l with
          | nil=>simp [slots] at hi
          | cons p l ih=>simp only [slots,mem_insert] at hi; aesop
        obtain ⟨p,hp,he|he⟩:=hslot _ _ hi <;>
          obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hp <;> subst i <;>
          simp [A,pairMatrix,show (⟨start,by omega⟩ : Fin (pairCount N.val)) ≠
          ⟨start+(j.val+1),by omega⟩ by intro h; have := congrArg Fin.val h; omega]
      · have hn := ih (start+1) (by omega)
        -- `ofFn` tail equality is only natural-number associativity.
        convert hn using 2 <;> ext j <;> simp <;> omega
  simpa [prefixList, A] using hinterval 0 r (by omega)

end Paper.CanonicalPairFrame

namespace Paper.CanonicalPairFrame
open YM.CF YM.CF.Fock YM.CF.Fock.PairedPfPhase
open Step17Source.Occupied.Native Step17Source.Occupied.NativePair
open XuGap.ActualU2QuaternionicBasis XuGap.ActualU2PairParticleHole
open Matrix Complex Finset
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace BigOperators
attribute [local instance] opCStarAlgebra
attribute [local instance] YM.CF.Fock.NativeExteriorBridge.pairSlotOrder
variable (N : ℕ+)

/-- Same principal Pfaffian phase for an arbitrary sorted subset of
whole pairs, including the chiral reference subset. -/
def liftedPairs (a : List (Fin (pairCount N.val))) : List (I N×I N) :=
  a.map fun i=>((i,0),(i,1))

lemma ordered_lifted (a : List (Fin (pairCount N.val)))
    (ha : a.Pairwise (·<·)) :
    OrderedPairs (pairMatrix (fun _ : Fin (pairCount N.val)=>1)) (liftedPairs N a) := by
  have hs (l : List (Fin (pairCount N.val))) (i : I N) :
      i∈slots (liftedPairs N l) ↔ i.1∈l := by
    induction l with
    | nil=>simp [liftedPairs,slots]
    | cons x l ih=>
      rcases i with ⟨a,b⟩
      fin_cases b <;> simp [liftedPairs,slots,ih]
  induction a with
  | nil=>trivial
  | cons a l ih=>
    have hh := List.pairwise_cons.mp ha
    refine ⟨?_,?_,?_,?_,ih hh.2⟩
    · change a.val*2+0<a.val*2+1; omega
    · intro i hi
      have hh' := hh.1 i.1 ((hs l i).1 hi)
      change a.val*2+1<i.1.val*2+i.2.val
      omega
    · simp [pairMatrix]
    · intro i hi
      have hn : a≠i.1 := ne_of_lt (hh.1 i.1 ((hs l i).1 hi))
      simp [pairMatrix,hn]

end Paper.CanonicalPairFrame
