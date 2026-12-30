import ActualForwardRaw

/-! Exact top source for separated marked products of the two corrected
chiral bilinears, BEFORE any changed-law rectangular/RG bound. -/
namespace Step17Source.Occupied.Marked
noncomputable section
open Matrix Complex
open scoped Matrix BigOperators
open CliffordAlgebra
open XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualU2PairParticleHole XuGap.ActualU2LinearParticleHole
open XuGap.ActualU2FieldExteriorRepresentation XuGap.ActualU2ActualParticleHoleWick
open XuGap.ActualU2PairedTopRecursion XuGap.ActualU2QuaternionicBasis
open XuGap.ActualU2TopReferenceVacuum
open Step17Source.Occupied.Native Step17Source.Occupied.Reindex
open Step17Source.Occupied.Orientation Step17Source.Occupied.NativePair
open Step17Source.Bilinear

section PairNormalOrdering
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
local notation "Ext" => ExteriorAlgebra ℂ V
local notation "ι₀" => ExteriorAlgebra.ι ℂ
variable (B : LinearMap.BilinForm ℂ V)
variable (hB : B.toQuadraticMap=(0:QuadraticForm ℂ V)-0)

def centeredPair (v w : V) : Ext :=
  ι₀ v * ι₀ w + B v w • 1

theorem changeForm_centeredPair_mul (v w : V) (y : Ext)
    (hv : contractLeft (Q := (0:QuadraticForm ℂ V)) (B v) (changeForm hB y) = 0)
    (hw : contractLeft (Q := (0:QuadraticForm ℂ V)) (B w) (changeForm hB y) = 0) :
    changeForm hB (centeredPair B v w * y) =
      ι₀ v * ι₀ w * changeForm hB y := by
  unfold centeredPair
  rw [add_mul,mul_assoc,smul_mul_assoc,one_mul,map_add,map_smul,
    changeForm_ι_mul,changeForm_ι_mul,hw,sub_zero,contractLeft_ι_mul,hv,mul_zero,sub_zero]
  rw [mul_assoc]
  abel

theorem contractLeft_pair_mul_zero (d : Module.Dual ℂ V) (v w : V) (y : Ext)
    (hv : d v = 0) (hw : d w = 0)
    (hy : contractLeft (Q := (0:QuadraticForm ℂ V)) d y = 0) :
    contractLeft (Q := (0:QuadraticForm ℂ V)) d (ι₀ v * ι₀ w * y) = 0 := by
  rw [mul_assoc,contractLeft_ι_mul,contractLeft_ι_mul,hv,hw,hy]
  simp

def plainPairs : List (V × V) → Ext
  | [] => 1
  | p :: l => ι₀ p.1 * ι₀ p.2 * plainPairs l

def centeredPairs : List (V × V) → Ext
  | [] => 1
  | p :: l => centeredPair B p.1 p.2 * centeredPairs l

theorem contractLeft_plainPairs_zero (d : Module.Dual ℂ V) (l : List (V × V))
    (h : ∀ p∈l,d p.1=0 ∧ d p.2=0) :
    contractLeft (Q := (0:QuadraticForm ℂ V)) d (plainPairs l) = 0 := by
  induction l with
  | nil => simp [plainPairs]
  | cons p l ih =>
    rw [plainPairs]
    exact contractLeft_pair_mul_zero d p.1 p.2 _ (h p (by simp)).1 (h p (by simp)).2
      (ih (fun q hq => h q (by simp [hq])))

def disjointContacts (p q : V × V) : Prop :=
  B p.1 q.1=0 ∧ B p.1 q.2=0 ∧ B p.2 q.1=0 ∧ B p.2 q.2=0

theorem changeForm_centeredPairs (l : List (V × V))
    (h : l.Pairwise (disjointContacts B)) :
    changeForm hB (centeredPairs B l) = plainPairs l := by
  induction l with
  | nil => simp [centeredPairs,plainPairs]
  | cons p l ih =>
    obtain ⟨hp,hl⟩ := List.pairwise_cons.mp h
    rw [centeredPairs,plainPairs,changeForm_centeredPair_mul B hB]
    · rw [ih hl]
    · rw [ih hl]
      exact contractLeft_plainPairs_zero _ _ (fun q hq => ⟨(hp q hq).1,(hp q hq).2.1⟩)
    · rw [ih hl]
      exact contractLeft_plainPairs_zero _ _ (fun q hq => ⟨(hp q hq).2.2.1,(hp q hq).2.2.2⟩)

end PairNormalOrdering

end
end Step17Source.Occupied.Marked

namespace Step17Source.Occupied.Marked
noncomputable section
open Matrix Complex
open scoped Matrix BigOperators
open CliffordAlgebra
open XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualU2PairParticleHole XuGap.ActualU2LinearParticleHole
open XuGap.ActualU2FieldExteriorRepresentation XuGap.ActualU2ActualParticleHoleWick
open XuGap.ActualU2PairedTopRecursion XuGap.ActualU2QuaternionicBasis
open XuGap.ActualU2TopReferenceVacuum
open Step17Source.Occupied.Native Step17Source.Occupied.Reindex
open Step17Source.Occupied.Orientation Step17Source.Occupied.NativePair
open Step17Source.Bilinear

variable (N : ℕ+)

def pairRowMap : (Paper.Component N→ℂ) →ₗ[ℂ] PVec (pairCount N.val) where
  toFun v i := v ((slotEquiv N (targetCut N)) (pairToSlot N.val i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pairAlgebraMap : Paper.Grassmann N →ₐ[ℂ] PFock (pairCount N.val) :=
  ExteriorAlgebra.map (pairRowMap N)

theorem pairRowMap_basis (p : Paper.Component N) :
    pairRowMap N (Pi.single p 1) = basisVec (targetPairIndex N p) := by
  funext i
  have e : (slotEquiv N (targetCut N)) (pairToSlot N.val i) = p ↔ i=targetPairIndex N p := by
    constructor
    · intro h
      unfold targetPairIndex
      rw [←h,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    · intro h
      rw [h,targetPairIndex,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  change (Pi.single p (1:ℂ) : Paper.Component N→ℂ) ((slotEquiv N (targetCut N)) (pairToSlot N.val i)) =
    (Pi.single (targetPairIndex N p) (1:ℂ) : PVec (pairCount N.val)) i
  simp only [Pi.single_apply,e]

@[simp] theorem pairAlgebraMap_gluino (p : Paper.Component N) :
    pairAlgebraMap N (Paper.gluino p) = ExteriorAlgebra.ι ℂ (basisVec (targetPairIndex N p)) := by
  rw [pairAlgebraMap,Paper.gluino,ExteriorAlgebra.map_apply_ι,pairRowMap_basis]

theorem pairAlgebraMap_contact (p q : Paper.Component N) :
    pairAlgebraMap N (pairWithContact p q) =
      centeredPair (contactB (nativePlus N.val)) (basisVec (targetPairIndex N p)) (basisVec (targetPairIndex N q)) := by
  simp [pairWithContact,centeredPair,pairContact_eq N]

/-- Full linear functional on the actual finite target Grassmann algebra.
This extends the earlier monomial theorem only by exact linearity. -/
def rawTargetFunctional (U : Paper.GaugeField (N*2)) : Paper.Grassmann N →ₗ[ℂ] ℂ :=
  Paper.berezin.comp (LinearMap.mulLeft ℂ (Paper.gaussian (originalKernel U)))

def pairedRawFunctional (L : Frame N) : Paper.Grassmann N →ₗ[ℂ] ℂ where
  toFun x := pairedReferenceBra (nativePlus N.val) (pairedPlusEquiv (nativePlus N.val) (nativePlusEquiv N.val))
      (fieldExterior (nativePlus N.val) (reverse (pairAlgebraMap N x)) (pairWedge (pairedColumns N L)))
  map_add' _ _ := by simp only [map_add,LinearMap.add_apply]
  map_smul' _ _ := by simp only [map_smul,LinearMap.smul_apply,RingHom.id_apply]

theorem full_raw_target_functional (hEven : Even N.val)
    (β : ℝ) {c : Paper.SU2 → ℝ} (hc : Paper.IsCutoff c)
    (U : Paper.GaugeField (N*2)) (hw : Paper.wilsonWeight β c U ≠ 0)
    (L : Frame N) (hL : GoodPairs (antiunitary N) (occupiedRange N U) L) :
    rawTargetFunctional N U = orientationSign N • pairedRawFunctional N L := by
  apply ExteriorAlgebra.lhom_ext
  intro k
  ext v
  let f : Fin k → SourceSlot N → ℂ := fun j i => v j ((slotEquiv N (targetCut N)) i)
  have hf : targetRows N f = v := by
    funext j i
    change v j ((slotEquiv N (targetCut N)) ((slotEquiv N (targetCut N)).symm i)) = v j i
    rw [Equiv.apply_symm_apply]
  have h1 := actual_raw_word N β hc U hw f
  have h2 := original_raw_matrix_element N hEven β hc U hw L hL f
  rw [hf,h2] at h1
  simp only [LinearMap.compAlternatingMap_apply,LinearMap.smul_apply,smul_eq_mul]
  change Paper.berezin (Paper.gaussian (originalKernel U) * ExteriorAlgebra.ιMulti ℂ k v) =
    orientationSign N * pairedReferenceBra (nativePlus N.val) _ (fieldExterior (nativePlus N.val)
      (reverse (pairAlgebraMap N (ExteriorAlgebra.ιMulti ℂ k v))) (pairWedge (pairedColumns N L)))
  rw [pairAlgebraMap,ExteriorAlgebra.map_apply_ιMulti]
  exact h1

end
end Step17Source.Occupied.Marked

namespace Step17Source.Occupied.Marked
noncomputable section
open Matrix Complex
open scoped Matrix BigOperators
open CliffordAlgebra
open XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualU2PairParticleHole XuGap.ActualU2LinearParticleHole
open XuGap.ActualU2FieldExteriorRepresentation XuGap.ActualU2ActualParticleHoleWick
open XuGap.ActualU2PairedTopRecursion XuGap.ActualU2QuaternionicBasis
open XuGap.ActualU2TopReferenceVacuum
open Step17Source.Occupied.Native Step17Source.Occupied.Reindex
open Step17Source.Occupied.Orientation Step17Source.Occupied.NativePair
open Step17Source.Bilinear

variable (N : ℕ+)
abbrev Mark := Paper.Lattice N × Bool
def pairBasis (p : Paper.Component N) : PVec (pairCount N.val) :=
  basisVec (targetPairIndex N p)
local notation "ι₀" => ExteriorAlgebra.ι ℂ
local notation "B₀" => contactB (nativePlus N.val)
local notation "change₀" => changeForm (contactB_zeroQuadratic (nativePlus N.val))

def plainMark (m : Mark N) : PFock (pairCount N.val) :=
  ∑ a, ∑ b, ∑ col : Fin 3, (originalCharge * chiralProjector m.2) a b •
    (ι₀ (pairBasis N (m.1,a,col)) * ι₀ (pairBasis N (m.1,b,col)))

def plainMarkWord (l : List (Mark N)) : PFock (pairCount N.val) :=
  (l.map (plainMark N)).prod

def originalMarkWord (l : List (Mark N)) : Paper.Grassmann N :=
  (l.map (fun m => originalCenteredBilinear m.1 m.2)).prod

def literalMarkWord (l : List (Mark N)) : Paper.Grassmann N :=
  (l.map (fun m => Paper.latticeField m.1 (Paper.trivialField (N*2)) (.bilinear m.2))).prod

theorem actual_contact_cross_site (p q : Paper.Component N) (h : p.1≠q.1) :
    B₀ (pairBasis N p) (pairBasis N q) = 0 := by
  rw [pairBasis,pairBasis,←pairContact_eq N]
  exact pairContact_distinct_sites p q h

theorem contractLeft_plainMark_mul (p : Paper.Component N) (m : Mark N)
    (h : p.1≠m.1) (y : PFock (pairCount N.val))
    (hy : contractLeft (Q := (0:QuadraticForm ℂ (PVec (pairCount N.val)))) (B₀ (pairBasis N p)) y = 0) :
    contractLeft (Q := (0:QuadraticForm ℂ (PVec (pairCount N.val)))) (B₀ (pairBasis N p)) (plainMark N m * y) = 0 := by
  unfold plainMark
  simp only [Finset.sum_mul,smul_mul_assoc,map_sum,map_smul]
  apply Finset.sum_eq_zero
  intro a _
  apply Finset.sum_eq_zero
  intro b _
  apply Finset.sum_eq_zero
  intro col _
  rw [contractLeft_pair_mul_zero _ _ _ _ (actual_contact_cross_site N p (m.1,a,col) h)
    (actual_contact_cross_site N p (m.1,b,col) h) hy,smul_zero]

theorem contractLeft_plainMarkWord (p : Paper.Component N) (l : List (Mark N))
    (h : ∀ m∈l,p.1≠m.1) :
    contractLeft (Q := (0:QuadraticForm ℂ (PVec (pairCount N.val)))) (B₀ (pairBasis N p)) (plainMarkWord N l) = 0 := by
  induction l with
  | nil => simp [plainMarkWord]
  | cons m l ih =>
    change contractLeft _ (plainMark N m * plainMarkWord N l) = _
    exact contractLeft_plainMark_mul N p m (h m (by simp)) _ (ih (fun q hq => h q (by simp [hq])))

theorem changeForm_markWord (l : List (Mark N))
    (h : l.Pairwise (fun m m' => m.1≠m'.1)) :
    change₀ (pairAlgebraMap N (originalMarkWord N l)) = plainMarkWord N l := by
  induction l with
  | nil => simp [originalMarkWord,plainMarkWord]
  | cons m l ih =>
    obtain ⟨hm,hl⟩ := List.pairwise_cons.mp h
    change change₀ (pairAlgebraMap N (originalCenteredBilinear m.1 m.2 * originalMarkWord N l)) =
      plainMark N m * plainMarkWord N l
    rw [originalCenteredBilinear_pair,map_mul]
    simp only [map_sum,map_smul,pairAlgebraMap_contact,Finset.sum_mul,smul_mul_assoc]
    unfold plainMark
    simp only [Finset.sum_mul,smul_mul_assoc]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro col _
    congr 1
    rw [changeForm_centeredPair_mul B₀ (contactB_zeroQuadratic (nativePlus N.val))]
    · rw [ih hl]
      rfl
    · rw [ih hl]
      exact contractLeft_plainMarkWord N (m.1,a,col) l hm
    · rw [ih hl]
      exact contractLeft_plainMarkWord N (m.1,b,col) l hm

end
end Step17Source.Occupied.Marked

namespace Step17Source.Occupied.Marked
noncomputable section
open Matrix Complex MeasureTheory
open scoped Matrix BigOperators
open CliffordAlgebra
open XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualU2PairParticleHole XuGap.ActualU2LinearParticleHole
open XuGap.ActualU2FieldExteriorRepresentation XuGap.ActualU2ActualParticleHoleWick
open XuGap.ActualU2PairedTopRecursion XuGap.ActualU2QuaternionicBasis
open XuGap.ActualU2TopReferenceVacuum
open Step17Source.Occupied.Native Step17Source.Occupied.Reindex
open Step17Source.Occupied.Orientation Step17Source.Occupied.NativePair
open Step17Source.Bilinear

variable (N : ℕ+)

/-- An actual two-letter mark is even in the exterior algebra and hence
commutes with every exterior word. This is CAR, not statistical independence. -/
theorem plainMark_central (m : Mark N) :
    plainMark N m ∈ Paper.Central (PairSlot (pairCount N.val)) := by
  apply Paper.central_of_even
  unfold plainMark
  have h (p : Paper.Component N) :
      Paper.subst (-1 : Matrix (PairSlot (pairCount N.val)) _ ℂ)
        (ExteriorAlgebra.ι ℂ (pairBasis N p)) = -ExteriorAlgebra.ι ℂ (pairBasis N p) := by
    change Paper.subst (-1 : Matrix (PairSlot (pairCount N.val)) _ ℂ)
      (Paper.gen (targetPairIndex N p)) = -Paper.gen (targetPairIndex N p)
    rw [Paper.subst_gen]
    simp [Matrix.one_apply]
  simp only [map_sum,map_smul,map_mul,h,neg_mul_neg]

theorem reverse_plainMark (m : Mark N) :
    reverse (plainMark N m) = -plainMark N m := by
  unfold plainMark
  simp only [map_sum,map_smul,reverse.map_mul,reverse_ι,←Finset.sum_neg_distrib,←smul_neg]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro col _
  rw [eq_neg_of_add_eq_zero_right (ExteriorAlgebra.ι_add_mul_swap (R:=ℂ)
    (pairBasis N (m.1,a,col)) (pairBasis N (m.1,b,col)))]

/-- Each retained mark contributes two oriented letters. For a word of
p marks the forward phase is i^(2p), with no independent source refit. -/
theorem reverse_plainMarkWord (l : List (Mark N)) :
    reverse (plainMarkWord N l) = Complex.I^(2*l.length) • plainMarkWord N l := by
  induction l with
  | nil => simp [plainMarkWord]
  | cons m l ih =>
    change reverse (plainMark N m * plainMarkWord N l) =
      I^(2*(l.length+1)) • (plainMark N m * plainMarkWord N l)
    rw [reverse.map_mul,ih,reverse_plainMark,smul_mul_assoc,mul_neg,
      (Subalgebra.mem_center_iff.mp (plainMark_central N m) (plainMarkWord N l)),
      Nat.mul_succ,pow_add,Complex.I_sq,mul_neg_one,neg_smul,smul_neg]

def fockMarkedRead (L : Frame N) (l : List (Mark N)) : ℂ :=
  Complex.I^(2*l.length) *
    pairedReferenceBra (nativePlus N.val) (pairedPlusEquiv (nativePlus N.val) (nativePlusEquiv N.val))
      (xExterior (nativePlus N.val) (plainMarkWord N l) (pairWedge (pairedColumns N L)))

/-- Literal finite, joined product: one ket, one bra, one signed vacuum.
The absence of cross *local* contacts does not remove Wick contractions
or connected terms of the actual occupied state between different marks. -/
theorem original_markedProduct_read (hEven : Even N.val)
    (β : ℝ) {c : Paper.SU2 → ℝ} (hc : Paper.IsCutoff c)
    (U : Paper.GaugeField (N*2)) (hw : Paper.wilsonWeight β c U ≠ 0)
    (L : Frame N) (hL : GoodPairs (antiunitary N) (occupiedRange N U) L)
    (l : List (Mark N)) (h : l.Pairwise (fun m m' => m.1≠m'.1)) :
    Paper.berezin (Paper.gaussian (originalKernel U) * originalMarkWord N l) =
      orientationSign N * fockMarkedRead N L l := by
  have he := LinearMap.congr_fun (full_raw_target_functional N hEven β hc U hw L hL)
    (originalMarkWord N l)
  change Paper.berezin (Paper.gaussian (originalKernel U) * originalMarkWord N l) = orientationSign N * pairedReferenceBra (nativePlus N.val) _
    (fieldExterior (nativePlus N.val) (reverse (pairAlgebraMap N (originalMarkWord N l)))
      (pairWedge (pairedColumns N L))) at he
  rw [he,actual_pair_wick_all_degrees,changeForm_markWord N l h,reverse_plainMarkWord]
  simp [fockMarkedRead]

theorem phaseMap_markWord (l : List (Mark N)) :
    phaseMap N (literalMarkWord N l) = originalMarkWord N l := by
  induction l with
  | nil => simp [literalMarkWord,originalMarkWord]
  | cons m l ih =>
    change phaseMap N (Paper.latticeField m.1 _ (.bilinear m.2) * literalMarkWord N l) =
      originalCenteredBilinear m.1 m.2 * originalMarkWord N l
    rw [map_mul,phaseMap_centeredBilinear,ih]

/-- On the true fine gauge law, the literal target word and its entire
original-convention centered word have equal complete Berezin read. -/
theorem target_markWord_phase (U : Paper.GaugeField (N*2)) (l : List (Mark N)) :
    Paper.berezin (Paper.gaussian (targetKernel N U) * literalMarkWord N l) =
      Paper.berezin (Paper.gaussian (originalKernel U) * originalMarkWord N l) := by
  have e := berezin_phaseMap (Paper.gaussian (targetKernel N U) * literalMarkWord N l)
  rw [map_mul,phaseMap_gaussian,phaseMap_markWord N,
    show -(targetKernel N U)=originalKernel U from (originalKernel_eq U).symm] at e
  exact e.symm

def fockMarkedIntegral (β : ℝ) (c : Paper.SU2 → ℝ) (L : Frames N) (l : List (Mark N)) : ℂ :=
  ∫ U, (Paper.wilsonWeight β c U:ℂ)*fockMarkedRead N (L U) l ∂Paper.gaugeMeasure (N*2)

theorem weighted_fock_marked_eq (hEven : Even N.val)
    (β : ℝ) {c : Paper.SU2 → ℝ} (hc : Paper.IsCutoff c)
    (L : Frames N) (hL : FrameOnSupport N β c L)
    (l : List (Mark N)) (h : l.Pairwise (fun m m' => m.1≠m'.1)) :
    (fun U => (Paper.wilsonWeight β c U:ℂ)*fockMarkedRead N (L U) l) =
      fun U => (orientationSign N)⁻¹ * ((Paper.wilsonWeight β c U:ℂ)*
        Paper.berezin (Paper.gaussian (targetKernel N U) * literalMarkWord N l)) := by
  funext U
  by_cases hw : Paper.wilsonWeight β c U=0
  · simp [hw]
  · rw [target_markWord_phase,original_markedProduct_read N hEven β hc U hw (L U) (hL U hw) l h]
    field_simp [orientationSign_ne N]

theorem fock_marked_integrable (hEven : Even N.val)
    (β : ℝ) {c : Paper.SU2 → ℝ} (hc : Paper.IsCutoff c)
    (L : Frames N) (hL : FrameOnSupport N β c L)
    (l : List (Mark N)) (h : l.Pairwise (fun m m' => m.1≠m'.1)) :
    Integrable (fun U => (Paper.wilsonWeight β c U:ℂ)*fockMarkedRead N (L U) l)
      (Paper.gaugeMeasure (N*2)) := by
  rw [weighted_fock_marked_eq N hEven β hc L hL l h]
  exact (target_constant_integrable N β hc (literalMarkWord N l)).const_mul _

/-- The actual literal separated marked bilinear product divided by the
same nonzero signed vacuum. No product of normalized subset expectations. -/
theorem literal_marked_product_normalized (hEven : Even N.val)
    (β : ℝ) {c : Paper.SU2 → ℝ} (hc : Paper.IsCutoff c)
    (L : Frames N) (hL : FrameOnSupport N β c L)
    (l : List (Mark N)) (h : l.Pairwise (fun m m' => m.1≠m'.1)) :
    Paper.expectation β c (fun _ => literalMarkWord N l) =
      fockMarkedIntegral N β c L l / fockVacuumIntegral N β c L := by
  have h1 : fockMarkedIntegral N β c L l =
      (orientationSign N)⁻¹ * Paper.latticeIntegral β c (fun _ => literalMarkWord N l) := by
    unfold fockMarkedIntegral
    rw [weighted_fock_marked_eq N hEven β hc L hL l h,integral_const_mul]
    rfl
  have h2 : Paper.latticeIntegral (N:=N) β c (fun _ => 1) =
      orientationSign N * fockVacuumIntegral N β c L := by
    rw [latticeVacuum_phaseMap,linked_vacuum_integral N β hc,fockVacuumIntegral_eq N hEven β hc L hL]
  unfold Paper.expectation
  rw [h1,h2]
  field_simp [orientationSign_ne N,fockVacuumIntegral_ne N hEven β hc L hL]

end
end Step17Source.Occupied.Marked

#print axioms Step17Source.Occupied.Marked.changeForm_centeredPair_mul
#print axioms Step17Source.Occupied.Marked.contractLeft_pair_mul_zero
#print axioms Step17Source.Occupied.Marked.contractLeft_plainPairs_zero
#print axioms Step17Source.Occupied.Marked.changeForm_centeredPairs
#print axioms Step17Source.Occupied.Marked.pairRowMap_basis
#print axioms Step17Source.Occupied.Marked.pairAlgebraMap_gluino
#print axioms Step17Source.Occupied.Marked.pairAlgebraMap_contact
#print axioms Step17Source.Occupied.Marked.full_raw_target_functional
#print axioms Step17Source.Occupied.Marked.actual_contact_cross_site
#print axioms Step17Source.Occupied.Marked.contractLeft_plainMark_mul
#print axioms Step17Source.Occupied.Marked.contractLeft_plainMarkWord
#print axioms Step17Source.Occupied.Marked.changeForm_markWord
#print axioms Step17Source.Occupied.Marked.plainMark_central
#print axioms Step17Source.Occupied.Marked.reverse_plainMark
#print axioms Step17Source.Occupied.Marked.reverse_plainMarkWord
#print axioms Step17Source.Occupied.Marked.original_markedProduct_read
#print axioms Step17Source.Occupied.Marked.phaseMap_markWord
#print axioms Step17Source.Occupied.Marked.target_markWord_phase
#print axioms Step17Source.Occupied.Marked.weighted_fock_marked_eq
#print axioms Step17Source.Occupied.Marked.fock_marked_integrable
#print axioms Step17Source.Occupied.Marked.literal_marked_product_normalized
