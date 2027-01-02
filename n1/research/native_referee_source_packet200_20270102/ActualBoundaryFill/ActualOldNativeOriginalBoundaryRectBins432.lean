import ActualOldNativeOriginalBoundaryFiniteFill432
namespace XuGap.ActualRepairRectCuts432
open ActualNativeFaceSelectorBall851
noncomputable section

structure Rect where
  lo:Index
  hi:Index
  ordered:∀j,lo j≤hi j

instance : DecidableEq Rect:=Classical.decEq _

def contains (R:Rect)(x:Fin 4→ℚ):Prop:=
  ∀j,(R.lo j:ℚ)≤x j ∧ x j≤(R.hi j:ℚ)

def relInterior (R:Rect)(x:Fin 4→ℚ):Prop:=
  ∀j,if R.lo j=R.hi j then x j=(R.lo j:ℚ)
    else (R.lo j:ℚ)<x j ∧ x j<(R.hi j:ℚ)

def subrect (R P:Rect):Prop:=
  ∀j,P.lo j≤R.lo j ∧ R.hi j≤P.hi j

def meets (P Q:Rect):Prop:=
  ∀j,P.lo j≤Q.hi j ∧ Q.lo j≤P.hi j

def active (R:Rect):Finset (Fin 4):=
  Finset.univ.filter (fun j=>R.lo j<R.hi j)

def dim (R:Rect):ℕ:=(active R).card


end
end XuGap.ActualRepairRectCuts432
namespace XuGap.ActualRepairRectCuts432
open ActualNativeFaceSelectorBall851 ActualRepairInstructionOrbit851
  ActualRepairCompactAngle851 ActualFiniteSU2OverlapU01 ActualNativeQuaternionChord851 ActualNativeCurvatureChord851
noncomputable section

def integralContains432 (P:Rect)(x:Index):Prop:=∀j,P.lo j≤x j∧x j≤P.hi j

def actualBoundaryFaceVertex432 (P:Rect)(j:Fin 4)(b:Bool)(x:Index):Prop:=
  j∈active P∧integralContains432 P x∧
    x j=(if b then P.hi j else P.lo j)

def actualBoundaryVertex432 (P:Rect)(x:Index):Prop:=
  ∃j b,actualBoundaryFaceVertex432 P j b x

def actualIntegerL1Nat432 (x y:Index):ℕ:=∑j:Fin 4,(x j-y j).natAbs

theorem actualIntegerL1Cast432 (x y:Index):
    (actualIntegerL1Nat432 x y:ℝ)=actualBoundaryL1432 x y:=by
  unfold actualIntegerL1Nat432 actualBoundaryL1432
  push_cast
  apply Finset.sum_congr rfl
  intro j _
  rw [Nat.cast_natAbs,Int.cast_abs,Int.cast_sub]

theorem actualIntegerL1NatZero432 (x y:Index)(h:actualIntegerL1Nat432 x y=0):x=y:=by
  funext j
  have hh:(x j-y j).natAbs≤actualIntegerL1Nat432 x y:=
    Finset.single_le_sum (f:=fun k:Fin 4=>(x k-y k).natAbs) (fun _ _=>Nat.zero_le _) (Finset.mem_univ j)
  rw [h] at hh
  omega

def actualTowardCoordinate432 (x y:Index)(j:Fin 4):Index:=
  fun k=>if k=j then if x j<y j then x j+1 else x j-1 else x k

theorem actualTowardStaysFace432 (P:Rect)(i:Fin 4)(b:Bool)(x y:Index)(j:Fin 4)
    (hx:actualBoundaryFaceVertex432 P i b x)(hy:actualBoundaryFaceVertex432 P i b y)
    (hxy:x j≠y j):
    actualBoundaryFaceVertex432 P i b (actualTowardCoordinate432 x y j)∧
      actualIntegerL1Nat432 x (actualTowardCoordinate432 x y j)=1∧
      actualIntegerL1Nat432 (actualTowardCoordinate432 x y j) y+1=actualIntegerL1Nat432 x y:=by
  classical
  have hji:j≠i:=by
    intro he
    subst j
    exact hxy (hx.2.2.trans hy.2.2.symm)
  let z:=actualTowardCoordinate432 x y j
  have hz:actualBoundaryFaceVertex432 P i b z:=by
    refine ⟨hx.1,?_,?_⟩
    · intro k
      by_cases he:k=j
      · subst k
        have h1:=hx.2.1 j
        have h2:=hy.2.1 j
        by_cases h:x j<y j <;> simp [z,actualTowardCoordinate432,h] <;> omega
      · simpa [z,actualTowardCoordinate432,he] using hx.2.1 k
    · simpa [z,actualTowardCoordinate432,Ne.symm hji] using hx.2.2
  have hStep:actualIntegerL1Nat432 x z=1:=by
    unfold actualIntegerL1Nat432
    rw [←Finset.sum_erase_add _ _ (Finset.mem_univ j)]
    have hz0:∑k∈Finset.univ.erase j,(x k-z k).natAbs=0:=by
      apply Finset.sum_eq_zero
      intro k hk
      have hk':k≠j:=(Finset.mem_erase.mp hk).1
      simp [z,actualTowardCoordinate432,hk']
    rw [hz0,zero_add]
    by_cases hh:x j<y j <;> simp [z,actualTowardCoordinate432,hh]
  have hDown:actualIntegerL1Nat432 z y+1=actualIntegerL1Nat432 x y:=by
    unfold actualIntegerL1Nat432
    rw [←Finset.sum_erase_add _ _ (Finset.mem_univ j),
      ←Finset.sum_erase_add _ _ (Finset.mem_univ j)]
    have he:∑k∈Finset.univ.erase j,(z k-y k).natAbs=
      ∑k∈Finset.univ.erase j,(x k-y k).natAbs:=by
      apply Finset.sum_congr rfl
      intro k hk
      have hk':k≠j:=(Finset.mem_erase.mp hk).1
      simp [z,actualTowardCoordinate432,hk']
    rw [he]
    by_cases hh:x j<y j
    · simp [z,actualTowardCoordinate432,hh]
      omega
    · simp [z,actualTowardCoordinate432,hh]
      omega
  exact ⟨hz,hStep,hDown⟩

/-- Same actual face: unit monotone path induction in native integer
distance. Edge input is only on actual boundary grid neighbors. -/
theorem actualSameFaceRatioLipschitz432 (P:Rect)(ratio:Index→SU2)(A:ℝ)(hA:0≤A)
    (hEdge:∀i b x y,actualBoundaryFaceVertex432 P i b x→actualBoundaryFaceVertex432 P i b y→
      actualIntegerL1Nat432 x y=1→chord (ratio x*(ratio y)⁻¹)≤A)
    (i:Fin 4)(b:Bool)(x y:Index)
    (hx:actualBoundaryFaceVertex432 P i b x)(hy:actualBoundaryFaceVertex432 P i b y):
    chord (ratio x*(ratio y)⁻¹)≤A*actualBoundaryL1432 x y:=by
  rw [←actualIntegerL1Cast432]
  generalize hN:actualIntegerL1Nat432 x y=k
  induction k generalizing x with
  | zero =>
    have he:=actualIntegerL1NatZero432 x y hN
    subst x
    rw [mul_inv_cancel]
    have hz:chord (1:SU2)=0:=by unfold chord traceReal; norm_num [show fundamental (1:SU2)=(1:Mat2) from rfl, Matrix.trace,Fin.sum_univ_two]
    simp [hz]
  | succ k ih =>
    have hne:x≠y:=by
      intro h;subst x
      simp [actualIntegerL1Nat432] at hN
    have hj:∃j,x j≠y j:=by
      by_contra h;push_neg at h;exact hne (funext h)
    obtain ⟨j,hj⟩:=hj
    let z:=actualTowardCoordinate432 x y j
    obtain ⟨hz,hStep,hDown⟩:=actualTowardStaysFace432 P i b x y j hx hy hj
    have hEdge':chord (ratio x*(ratio z)⁻¹)≤A:=
      hEdge i b x z hx hz hStep
    have hN':actualIntegerL1Nat432 z y=k:=by
      change actualIntegerL1Nat432 z y+1=actualIntegerL1Nat432 x y at hDown
      omega
    have hTail:=ih z hz hN'
    have he:ratio x*(ratio y)⁻¹=
      (ratio x*(ratio z)⁻¹)*(ratio z*(ratio y)⁻¹):=by group
    rw [he]
    exact (nativeChordMul _ _).trans (by push_cast;linarith)

/-- Any two boundary mesh vertices lie on equal, adjacent or
opposite actual facets. Adjacent faces use the intersection
point with coordinates copied from original vertices (no extra
detours); opposite faces have separation at least C0. -/
theorem actualBoundaryRatioLipschitz432 (P:Rect)(ratio:Index→SU2)
    (C0:ℕ)(hC:0<C0)(hw:∀j∈active P,(C0:ℤ)≤P.hi j-P.lo j)
    (K:ℝ)(hK:0≤K)
    (hEdge:∀i b x y,actualBoundaryFaceVertex432 P i b x→actualBoundaryFaceVertex432 P i b y→
      actualIntegerL1Nat432 x y=1→chord (ratio x*(ratio y)⁻¹)≤K/(C0:ℝ))
    (x y:Index)(hx:actualBoundaryVertex432 P x)(hy:actualBoundaryVertex432 P y):
    chord (ratio x*(ratio y)⁻¹)≤max K 2/(C0:ℝ)*actualBoundaryL1432 x y:=by
  classical
  obtain ⟨i,b,hx⟩:=hx
  obtain ⟨j,b',hy⟩:=hy
  have hCq:(0:ℝ)<C0:=by exact_mod_cast hC
  have hEdge':∀i b u v,actualBoundaryFaceVertex432 P i b u→actualBoundaryFaceVertex432 P i b v→
      actualIntegerL1Nat432 u v=1→chord (ratio u*(ratio v)⁻¹)≤max K 2/(C0:ℝ):=by
    intro i b u v hu hv h
    exact (hEdge i b u v hu hv h).trans (div_le_div_of_nonneg_right (le_max_left _ _) hCq.le)
  let A:=max K 2/(C0:ℝ)
  have hA:0≤A:=by dsimp [A];positivity [le_max_right K (2:ℝ)]
  by_cases hij:i=j
  · subst j
    by_cases hb:b=b'
    · subst b'
      exact actualSameFaceRatioLipschitz432 P ratio A hA hEdge' i b x y hx hy
    · have hsep:(C0:ℤ)≤|x i-y i|:=by
        have hi:=hw i hx.1
        have h1:=hx.2.2
        have h2:=hy.2.2
        cases b <;> cases b' <;> simp_all <;>
          first | rw [abs_of_nonneg (by omega)];omega | rw [abs_of_nonpos (by omega)];omega
      have hD: (C0:ℝ)≤actualBoundaryL1432 x y:=by
        have hs:|((x i-y i:ℤ):ℝ)|≤actualBoundaryL1432 x y:=
          Finset.single_le_sum (f:=fun k:Fin 4=>|((x k-y k:ℤ):ℝ)|) (fun k _=>abs_nonneg _) (Finset.mem_univ i)
        have hsepR:(C0:ℝ)≤|((x i-y i:ℤ):ℝ)|:=by exact_mod_cast hsep
        exact hsepR.trans hs
      have hCap:chord (ratio x*(ratio y)⁻¹)≤2:=by
        let u:=ratio x*(ratio y)⁻¹
        have h:=chord_sq u
        have hn:=physicalUnitNorm u
        have h0:0≤chord u:=Real.sqrt_nonneg _
        have h1:-1≤(fundamental u 0 0).re:=by nlinarith [sq_nonneg (fundamental u 0 0).im,sq_nonneg (fundamental u 0 1).re,sq_nonneg (fundamental u 0 1).im]
        change chord u≤2
        nlinarith
      apply hCap.trans
      have hM:2≤max K 2:=le_max_right _ _
      have h1:2*(C0:ℝ)≤(max K 2)*actualBoundaryL1432 x y:=by nlinarith
      rw [div_mul_eq_mul_div]
      exact (le_div_iff₀ hCq).mpr h1
  · let z:Index:=fun k=>if k=j then y k else x k
    have hzI:actualBoundaryFaceVertex432 P i b z:=by
      refine ⟨hx.1,?_,?_⟩
      · intro k
        by_cases he:k=j
        · simpa [z,he] using hy.2.1 k
        · simpa [z,he] using hx.2.1 k
      · simpa [z,hij] using hx.2.2
    have hzJ:actualBoundaryFaceVertex432 P j b' z:=by
      refine ⟨hy.1,hzI.2.1,?_⟩
      simpa [z] using hy.2.2
    have hEq:actualBoundaryL1432 x z+actualBoundaryL1432 z y=actualBoundaryL1432 x y:=by
      unfold actualBoundaryL1432
      rw [←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      by_cases he:k=j <;> simp [z,he]
    have h1:=actualSameFaceRatioLipschitz432 P ratio A hA hEdge' i b x z hx hzI
    have h2:=actualSameFaceRatioLipschitz432 P ratio A hA hEdge' j b' z y hzJ hy
    have he:ratio x*(ratio y)⁻¹=(ratio x*(ratio z)⁻¹)*(ratio z*(ratio y)⁻¹):=by group
    rw [he]
    exact (nativeChordMul _ _).trans (by change _≤A*actualBoundaryL1432 x y; nlinarith)

#print axioms actualSameFaceRatioLipschitz432
#print axioms actualBoundaryRatioLipschitz432
end
end XuGap.ActualRepairRectCuts432



namespace XuGap.ActualRepairRectCuts432
open ActualNativeFaceSelectorBall851 ActualRepairInstructionOrbit851
  ActualRepairCompactAngle851 ActualFiniteSU2OverlapU01 ActualNativeCurvatureChord851
noncomputable section

abbrev ActualBoundaryFace432 (P:Rect):Type:=↥(active P)×Bool

abbrev ActualBoundaryBin432 (P:Rect)(J:ℕ):Type:=
  Σ a:ActualBoundaryFace432 P,
    ↥((active P).erase a.1.val)→Fin (J+1)

theorem actualBoundaryBinCard432 (P:Rect)(J:ℕ):
    Fintype.card (ActualBoundaryBin432 P J)
      = 2*dim P*(J+1)^(dim P-1):=by
  classical
  rw [Fintype.card_sigma]
  have hcard:∀a:ActualBoundaryFace432 P,
      Fintype.card (↥((active P).erase a.1.val)→Fin (J+1))=
        (J+1)^(dim P-1):=by
    intro a
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,
      Finset.card_erase_of_mem a.1.property]
    rfl
  simp_rw [hcard]
  simp [dim, Nat.mul_comm, Nat.mul_left_comm]

def actualBoundaryOffset432 (P:Rect)(x:Index)(j:Fin 4):ℕ:=
  (x j-P.lo j).toNat

def actualBoundaryWidth432 (P:Rect)(j:Fin 4):ℕ:=
  (P.hi j-P.lo j).toNat

theorem actualBoundaryOffsetLeWidth432(P:Rect)(x:Index)(j:Fin 4)
    (hx:integralContains432 P x):
    actualBoundaryOffset432 P x j≤actualBoundaryWidth432 P j:=by
  unfold actualBoundaryOffset432 actualBoundaryWidth432
  have hh:=hx j
  omega

def actualBoundaryDigit432 (P:Rect)(J:ℕ)(x:Index)
    (hx:integralContains432 P x)(j:↥(active P)):Fin (J+1):=by
  let w:=actualBoundaryWidth432 P j
  let u:=actualBoundaryOffset432 P x j
  have hw:0<w:=by
    have h:=j.property
    simp only [active,Finset.mem_filter,Finset.mem_univ,true_and] at h
    dsimp [w,actualBoundaryWidth432];omega
  have hu:u≤w:=actualBoundaryOffsetLeWidth432 P x j hx
  exact ⟨(J*u)/w, by
    apply Nat.lt_of_le_of_lt _ (Nat.lt_succ_self J)
    exact Nat.div_le_of_le_mul (by simpa [Nat.mul_comm] using Nat.mul_le_mul_left J hu)⟩

/-- Positive active width and true integer division. Equal bin number
implies J*|u-v| < w by the two remainder bounds. -/
theorem actualBoundaryEqualDigitGap432 (w J u v:ℕ)(hw:0<w)(hJ:0<J)
    (he:(J*u)/w=(J*v)/w):
    J*(u-v)<w ∧ J*(v-u)<w:=by
  have hu:=Nat.mod_add_div (J*u) w
  have hv:=Nat.mod_add_div (J*v) w
  have hu' := Nat.mod_lt (J*u) hw
  have hv' := Nat.mod_lt (J*v) hw
  rw [he] at hu
  by_cases huv:u≤v
  · constructor
    · simp [Nat.sub_eq_zero_of_le huv,hw]
    · rw [Nat.mul_sub_left_distrib]
      omega
  · have hvu:v≤u:=Nat.le_of_lt (Nat.lt_of_not_ge huv)
    constructor
    · rw [Nat.mul_sub_left_distrib]
      omega
    · simp [Nat.sub_eq_zero_of_le hvu,hw]

/-- Physical same-bin difference measured in unscaled common-lift
coordinates; actual width bound comes from selected endpoint cuts. -/
theorem actualBoundaryDigitPhysicalGap432(P:Rect)(J:ℕ)(hJ:0<J)
    (x y:Index)(hx:integralContains432 P x)(hy:integralContains432 P y)
    (j:↥(active P))
    (he:actualBoundaryDigit432 P J x hx j=actualBoundaryDigit432 P J y hy j):
    |((x j-y j:ℤ):ℝ)|<(actualBoundaryWidth432 P j:ℝ)/J:=by
  let w:=actualBoundaryWidth432 P j
  let u:=actualBoundaryOffset432 P x j
  let v:=actualBoundaryOffset432 P y j
  have hw:0<w:=by
    have h:=j.property
    simp only [active,Finset.mem_filter,Finset.mem_univ,true_and] at h
    dsimp [w,actualBoundaryWidth432];omega
  have h:J*u/w=J*v/w:=congrArg Fin.val he
  obtain ⟨hu,hv⟩:=actualBoundaryEqualDigitGap432 w J u v hw hJ h
  have hU:(u:ℤ)=x j-P.lo j:=Int.toNat_of_nonneg (by have hh:=hx j;omega)
  have hV:(v:ℤ)=y j-P.lo j:=Int.toNat_of_nonneg (by have hh:=hy j;omega)
  have hdiff:(x j-y j:ℤ)=(u:ℤ)-(v:ℤ):=by omega
  have hJ':(0:ℝ)<J:=by exact_mod_cast hJ
  rw [hdiff]
  apply (lt_div_iff₀ hJ').2
  by_cases huv:u≤v
  · have hh:(u:ℝ)≤v:=by exact_mod_cast huv
    push_cast
    rw [abs_of_nonpos (sub_nonpos.mpr hh)]
    have hvr:(v:ℝ)-u=(v-u:ℕ):=by rw [Nat.cast_sub huv]
    rw [neg_sub,hvr,mul_comm]
    exact_mod_cast hv
  · have hvu:v≤u:=Nat.le_of_lt (Nat.lt_of_not_ge huv)
    have hh:(v:ℝ)≤u:=by exact_mod_cast hvu
    push_cast
    rw [abs_of_nonneg (sub_nonneg.mpr hh)]
    rw [←Nat.cast_sub hvu,mul_comm]
    exact_mod_cast hu

/-- Use FIRST chosen facet witness only to choose a bin; point is
not a new repair instruction or a random net. Every actual boundary
vertex belongs to at least one actual facet. -/
def actualBoundaryChosenFace432(P:Rect)(x:Index)
    (hx:actualBoundaryVertex432 P x):ActualBoundaryFace432 P:=by
  let i:=Classical.choose hx
  let hi:=Classical.choose_spec hx
  let b:=Classical.choose hi
  exact (⟨i,(Classical.choose_spec hi).1⟩,b)

theorem actualBoundaryChosenFaceSpec432(P:Rect)(x:Index)
    (hx:actualBoundaryVertex432 P x):
    actualBoundaryFaceVertex432 P (actualBoundaryChosenFace432 P x hx).1.val
      (actualBoundaryChosenFace432 P x hx).2 x:=
  Classical.choose_spec (Classical.choose_spec hx)

def actualBoundaryBin432(P:Rect)(J:ℕ)(x:Index)
    (hx:actualBoundaryVertex432 P x):ActualBoundaryBin432 P J:=by
  let a:=actualBoundaryChosenFace432 P x hx
  have hA:=actualBoundaryChosenFaceSpec432 P x hx
  exact ⟨a,fun j=>actualBoundaryDigit432 P J x hA.2.1
      ⟨j.val,(Finset.mem_of_mem_erase j.property)⟩⟩

/-- Exact finite bin count bound. Select J=C*M with fixed C and M
later, hdim ≤3; even for lattice widths smaller than bin count,
the natural integer division is exact and empty bins harmless. -/
theorem actualBoundaryBinCardLe432(P:Rect)(J:ℕ)(hdim:dim P≤3):
    Fintype.card (ActualBoundaryBin432 P J)≤6*(J+1)^2:=by
  rw [actualBoundaryBinCard432]
  have hD:dim P=0∨dim P=1∨dim P=2∨dim P=3:=by omega
  rcases hD with h|h|h|h <;> rw [h] <;> simp <;> nlinarith [Nat.zero_le J, Nat.zero_le (J^2)]

/-- Read a digit from the exact dependent bin, with zero padding
outside its own active free coordinate set. Equality of whole
physical bin records gives literal per-coordinate digit equality. -/
def actualBoundaryBinRead432(P:Rect)(J:ℕ)
    (b:ActualBoundaryBin432 P J)(j:Fin 4):Fin (J+1):=
  if h:j∈(active P).erase b.1.1.val then b.2 ⟨j,h⟩ else 0

theorem actualBoundaryBinReadOwn432(P:Rect)(J:ℕ)(x:Index)
    (hx:actualBoundaryVertex432 P x)(j:↥(active P))
    (h:j.val≠(actualBoundaryChosenFace432 P x hx).1.val):
    actualBoundaryBinRead432 P J (actualBoundaryBin432 P J x hx) j.val=
      actualBoundaryDigit432 P J x (actualBoundaryChosenFaceSpec432 P x hx).2.1 j:=by
  have hh:j.val∈(active P).erase (actualBoundaryChosenFace432 P x hx).1.val:=
    Finset.mem_erase.mpr ⟨h,j.property⟩
  simp [actualBoundaryBinRead432,actualBoundaryBin432,hh]

theorem actualBoundaryBinL1Bound432(P:Rect)(J:ℕ)(hJ:0<J)
    (x y:Index)(hx:actualBoundaryVertex432 P x)(hy:actualBoundaryVertex432 P y)
    (W:ℝ)(hW:0≤W)(hw:∀j∈active P,(actualBoundaryWidth432 P j:ℝ)≤W)
    (he:actualBoundaryBin432 P J x hx=actualBoundaryBin432 P J y hy):
    actualBoundaryL1432 x y≤4*W/J:=by
  have ha:actualBoundaryChosenFace432 P x hx=
      actualBoundaryChosenFace432 P y hy:=congrArg Sigma.fst he
  have hX:=actualBoundaryChosenFaceSpec432 P x hx
  have hY:=actualBoundaryChosenFaceSpec432 P y hy
  have hJ':(0:ℝ)<J:=by exact_mod_cast hJ
  have hEach:∀j:Fin 4,|((x j-y j:ℤ):ℝ)|≤W/J:=by
    intro j
    by_cases hj:j∈active P
    · by_cases hi:j=(actualBoundaryChosenFace432 P x hx).1.val
      · have h1:=hX.2.2
        have h2:=hY.2.2
        rw [←ha] at h2
        rw [←hi] at h1 h2
        rw [h1,h2,sub_self,Int.cast_zero,abs_zero]
        positivity
      · let k:↥(active P):=⟨j,hj⟩
        have hi':j≠(actualBoundaryChosenFace432 P y hy).1.val:=by
          rw [←ha];exact hi
        have hd:actualBoundaryDigit432 P J x hX.2.1 k=
            actualBoundaryDigit432 P J y hY.2.1 k:=by
          have hh:=congrArg (fun b=>actualBoundaryBinRead432 P J b j) he
          rw [actualBoundaryBinReadOwn432 P J x hx k hi,
            actualBoundaryBinReadOwn432 P J y hy k hi'] at hh
          exact hh
        exact (actualBoundaryDigitPhysicalGap432 P J hJ x y hX.2.1 hY.2.1 k hd).le.trans
          (div_le_div_of_nonneg_right (hw j hj) hJ'.le)
    · have hfix:P.lo j=P.hi j:=by
        have ho:=P.ordered j
        simp [active] at hj
        omega
      have h1:=hX.2.1 j
      have h2:=hY.2.1 j
      have he':x j=y j:=by omega
      rw [he',sub_self,Int.cast_zero,abs_zero]
      positivity
  unfold actualBoundaryL1432
  calc
    _≤∑j:Fin 4,W/J:=Finset.sum_le_sum (fun j _=>hEach j)
    _=4*W/J:=by simp;ring

/-- Quantitative actual hole: choose J with an explicit margin against
the (uniform fixed) width and Lipschitz constant, and M large enough for
the finite candidate-patch versus actual facet-bin count. No new
continuous boundary map or arbitrary bin-family premise. -/
theorem actualBoundaryRectangleHole432 (P:Rect)(mesh:Finset Index)
    (hm:∀x∈mesh,actualBoundaryVertex432 P x)
    (ratio:Index→SU2)(A W:ℝ)(hA:0≤A)(hW:0≤W)
    (hw:∀j∈active P,(actualBoundaryWidth432 P j:ℝ)≤W)
    (hLip:∀x∈mesh,∀y∈mesh,
      chord (ratio x*(ratio y)⁻¹)≤A*actualBoundaryL1432 x y)
    (M J:ℕ)(hM:0<M)(hJ:0<J)(hdim:dim P≤3)
    (hSmall:A*(4*W/J)≤1/(64*M))
    (hCount:6*(J+1)^2<(M+1)^3):
    ∃p:SU2,∀x∈mesh,(1:ℝ)/(16*M)≤chord (p*(ratio x)⁻¹):=by
  classical
  let B:=↥mesh
  let bin:B→ActualBoundaryBin432 P J:=fun x=>actualBoundaryBin432 P J x (hm x x.property)
  have hC: Fintype.card (ActualBoundaryBin432 P J)<(M+1)^3:=
    (actualBoundaryBinCardLe432 P J hdim).trans_lt hCount
  have hD:∀x∈(Finset.univ:Finset B),∀y∈(Finset.univ:Finset B),
      bin x=bin y→chord (ratio x*(ratio y)⁻¹)≤1/(64*M):=by
    intro x _ y _ he
    have hL:=actualBoundaryBinL1Bound432 P J hJ x.val y.val
      (hm x x.property) (hm y y.property) W hW hw he
    exact (hLip x x.property y y.property).trans
      ((mul_le_mul_of_nonneg_left hL hA).trans hSmall)
  obtain ⟨p,hp⟩:=actualBoundaryMissedPoint432 (Finset.univ:Finset B)
      (fun x=>ratio x.val) bin M hM hC hD
  exact ⟨p,fun x hx=>hp ⟨x,hx⟩ (Finset.mem_univ _)⟩

/-- Fixed M,C independent of actual C0: actual diameter width W≤4κ C0,
boundary Lipschitz A0/C0, J=C*M, choose C≥1024 A0 κ and
M>6(C+1)^2. Both actual hole receiver inequalities follow. -/
theorem actualBoundaryFixedBinMargins432 (C M:ℕ)(A0 κ C0:ℝ)
    (hC:0<C)(hM:6*(C+1)^2<M)(hA:0≤A0)(hκ:0≤κ)(h0:0<C0)
    (hBig:1024*A0*κ≤C):
    (A0/C0)*(4*(4*κ*C0)/(C*M:ℕ))≤1/(64*(M:ℝ)) ∧
      6*(C*M+1)^2<(M+1)^3:=by
  have hM0:0<M:=by omega
  have hMr:(0:ℝ)<M:=by exact_mod_cast hM0
  have hCr:(0:ℝ)<C:=by exact_mod_cast hC
  constructor
  · push_cast
    apply (le_div_iff₀ (by positivity : (0:ℝ)<64*M)).2
    have he:(A0/C0)*(4*(4*κ*C0)/((C:ℝ)*M))*(64*M)
        =1024*A0*κ/C:=by field_simp <;> ring
    rw [he]
    exact (div_le_one hCr).2 hBig
  · have hJ:C*M+1≤(C+1)*M:=by
      rw [Nat.add_mul,one_mul];omega
    have hA':6*(C*M+1)^2≤6*((C+1)*M)^2:=by
      exact Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left hJ _)
    have hB:6*((C+1)*M)^2<M^3:=by
      calc
        _= (6*(C+1)^2)*M^2:=by ring
        _<M*M^2:=Nat.mul_lt_mul_of_pos_right hM (by positivity)
        _=M^3:=by ring
    exact hA'.trans_lt (hB.trans_le (Nat.pow_le_pow_left (Nat.le_succ M) 3))


#print axioms actualBoundaryRectangleHole432

end
end XuGap.ActualRepairRectCuts432

