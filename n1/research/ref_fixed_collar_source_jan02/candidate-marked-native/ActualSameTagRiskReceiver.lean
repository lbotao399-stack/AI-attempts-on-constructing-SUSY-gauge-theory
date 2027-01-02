import YM.CF.Prism.Col
import YM.CF.Haro.Cargo
import YM.CF.Oath.Saw
import ActualEvenPhaseReceipts
import ActualSameTagPrimitive
import ActualSameTagOathAssembly

/-! Native source candidate. The auxiliary mixed ribbon converts only a
same-tag coefficient for the existing derivative proof; it is never
inserted into the physical action. No native replay of this file yet. -/
set_option autoImplicit false
noncomputable section
namespace YM.CF.Prism.SameTagRisk
open Function Fintype Finset Fock Pastry Scree SU Skye Cube Lat Tulip MeasureTheory
open scoped Topology ContDiff ComplexConjugate
open Matrix RG Lattice
open scoped Matrix BigOperators Kronecker Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
variable {n:Side}

-- The actual SU(2) adjoint pairing is a signed permutation, not a dense
-- unitary. Thus its transformation incurs no colour row-sum loss.
def flipC (i:SU.Slot):SU.Slot := (i.1, ⟨2-i.2.val,by omega⟩)
def signC (i:SU.Slot):ℂ := if i.2.val=1 then -1 else 1

lemma flipC_involutive : Involutive flipC := by
  intro i
  apply Prod.ext
  · rfl
  · apply Fin.ext
    unfold flipC
    have h := i.2.isLt
    omega

lemma signC_norm (i:SU.Slot):‖signC i‖=1 := by
  unfold signC
  split <;> simp

lemma signC_flip (i:SU.Slot):signC (flipC i)=signC i := by
  unfold signC flipC
  have h := i.2.isLt
  split <;> split <;> simp_all <;> omega

lemma J_entry (u:Ket SU.Aux)(i j:SU.Slot):
    SU.Pair.fullM u i j = if i=flipC j then signC j else 0 := by
  obtain ⟨a,i⟩:=i
  obtain ⟨b,j⟩:=j
  fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
    simp [SU.Pair.fullM,SU.Pair.pairM,SU.Pair.pairing,flipC,signC,Matrix.kroneckerMap_apply]

def flipSingle (i:Single n):Single n := (i.1,flipC i.2)
lemma flipSingle_involutive : Involutive (flipSingle (n:=n)) := by
  intro i
  exact Prod.ext rfl (flipC_involutive i.2)

def sourcePair (b:Bool)(i j:Single n):Dwell n×Dwell n :=
  if b then ((true,i),(true,flipSingle j))
  else ((false,flipSingle i),(false,j))

def sourceSign (b:Bool)(i j:Single n):ℂ :=
  if b then signC j.2 else signC i.2

def converted (b:Bool)(A:Cipher n):Op (Single n) :=
  Matrix.of fun i j => sourceSign b i j *
    portB A.val (sourcePair b i j).1 (sourcePair b i j).2

def mixedRibbon (M:Op (Single n)):Cipher n :=
  ⟨faceD true false M,face_flour true false M⟩

def receiver (b:Bool)(F:InkD n):InkD n := fun V => mixedRibbon (converted b (F V))

lemma receiver_local {X:Hub n}{F:InkD n}
    (h:LocalOn X.val.2 F)(b:Bool):LocalOn X.val.2 (receiver b F) := by
  intro V W hw
  unfold receiver
  rw [h V W hw]

lemma mixed_port (M:Op (Single n))(i j:Single n):
    portB (mixedRibbon M).val (true,i) (false,j)=M i j := by
  unfold mixedRibbon faceD twinD
  simp_rw [SameTag.port_finsum,SameTag.port_linear,SameTag.port_put_pair]
  simp

lemma receiver_crib (b:Bool)(F:InkD n)(V:Pane n)(x y:Rock n)(i j:SU.Slot):
    crib (receiver b F) x y i j V =
      sourceSign b (x,i) (y,j) *
      portB (F V).val (sourcePair b (x,i) (y,j)).1 (sourcePair b (x,i) (y,j)).2 := by
  unfold crib mileT receiver
  exact mixed_port (converted b (F V)) (x,i) (y,j)

-- Synthetic price is attached to the original native unordered mask.
-- Repeated input has exactly zero coefficient and price.
def seenPair (b:Bool)(i j:Single n):Finset (Dwell n) :=
  {(sourcePair b i j).1,(sourcePair b i j).2}

def mixedPrice (b:Bool)(k:Finset (Dwell n)→ℝ)(K:Finset (Dwell n)):ℝ :=
  ∑ i:Single n,∑ j:Single n,
    if Haro.tray i j=K ∧ (sourcePair b i j).1≠(sourcePair b i j).2
    then k (seenPair b i j) else 0

lemma mixedPrice_nonneg (b:Bool)(k:Finset (Dwell n)→ℝ)
    (hk:∀ K,0≤k K)(K:Finset (Dwell n)):0≤mixedPrice b k K := by
  unfold mixedPrice
  exact sum_nonneg fun i _=>sum_nonneg fun j _=>by split <;> simp [hk]

lemma mixedPrice_tray (b:Bool)(k:Finset (Dwell n)→ℝ)(i j:Single n):
    mixedPrice b k (Haro.tray i j)=
      if (sourcePair b i j).1≠(sourcePair b i j).2 then k (seenPair b i j) else 0 := by
  unfold mixedPrice
  rw [sum_eq_single i]
  · rw [sum_eq_single j]
    · simp
    · intro j' _ h
      have hne:Haro.tray i j'≠Haro.tray i j := by
        intro e; exact h (congrArg Prod.snd (Haro.tray_in e))
      simp [hne]
    · simp
  · intro i' _ h
    apply sum_eq_zero
    intro j' _
    have hne:Haro.tray i' j'≠Haro.tray i j := by
      intro e; exact h (congrArg Prod.fst (Haro.tray_in e))
    simp [hne]
  · simp

lemma source_tariff {P:BudgetPoint}{o:Seat n}{h:ℝ}
    (b:Bool)(i j:Single n)(hne:(sourcePair b i j).1≠(sourcePair b i j).2):
    tariff P o h (seenPair b i j)=tariff P o h (Haro.tray i j) := by
  cases b <;>
    simp [tariff,endL,seenPair,sourcePair,Haro.tray,flipSingle,hne,Finset.card_insert_of_notMem]
 
-- Explicit finite sum receiver for the native colour-paired coefficients;
-- no use of the old mixed-only twice0 to erase either same-tag input.
lemma mixed_crumb (M:Op (Single n))(K:Finset (Dwell n)):
    crumb (mixedRibbon M).val K =
      ∑ i:Single n,∑ j:Single n,
        if Haro.tray i j=K then parity (true,i) {(false,j)}*M i j else 0 := by
  unfold mixedRibbon faceD twinD wire
  simp_rw [crumb_sum,crumb_scale]
  have hx (i j:Single n):put (true,i)*put (false,j)=
      parity (true,i) {(false,j)} • poke (Haro.tray i j) := by
    rw [show poke (Haro.tray i j)=parity (true,i) {(false,j)} •
      (put (true,i)*put (false,j)) from by
        unfold Haro.tray poke
        rw [Poly.tag_any (cane _) _ _ (by simp),Poly.tag_once]]
    rw [smul_smul,parity_sq,one_smul]
  simp_rw [hx,crumb_scale,chip]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  split <;> simp_all [mul_comm]


-- The exact signs are real ±1. Their composition preserves the
-- coefficientwise derivative budget, without a product-rule loss.
lemma signs_unit {P:BudgetPoint}{o:Seat n}{F:tangD n→ℂ}{v:ℝ}
    (h:Signs P o F v) (z:ℂ)(hz:‖z‖=1):
    Signs P o (fun w=> z*F w) v := by
  let L:ℂ→L[ℝ]ℂ := z • ContinuousLinearMap.id ℝ ℂ
  refine ⟨h.grade,L.contDiff.contDiffAt.comp 0 h.paid,fun j hj y p=>?_⟩
  change ‖iteratedFDeriv ℝ j (L ∘ F) 0 y‖≤_
  rw [L.iteratedFDeriv_comp_left (f:=F) h.paid (Nat.cast_le.mpr hj)]
  change ‖z*iteratedFDeriv ℝ j F 0 y‖≤_
  rw [norm_mul,hz,one_mul]
  exact h.token _ hj _ p

lemma sourceSign_norm (b:Bool)(i j:Single n):‖sourceSign b i j‖=1 := by
  cases b <;> simp [sourceSign,signC_norm]

lemma mixed_crumb_tray (M:Op (Single n))(i j:Single n):
    crumb (mixedRibbon M).val (Haro.tray i j)=
      parity (true,i) {(false,j)}*M i j := by
  rw [mixed_crumb]
  rw [sum_eq_single i]
  · rw [sum_eq_single j]
    · simp
    · intro j' _ h
      have hne:Haro.tray i j'≠Haro.tray i j := by
        intro e; exact h (congrArg Prod.snd (Haro.tray_in e))
      simp [hne]
    · simp
  · intro i' _ h
    apply sum_eq_zero
    intro j' _
    have hne:Haro.tray i' j'≠Haro.tray i j := by
      intro e; exact h (congrArg Prod.fst (Haro.tray_in e))
    simp [hne]
  · simp

lemma receiver_bed {P:BudgetPoint}{X:Hub n}{F:InkD n}
    {k:Finset (Dwell n)→ℝ}(h:∀ U,BedP P U F X k)
    (b:Bool)(V:Pane n):BedP P V (receiver b F) X (mixedPrice b k) := by
  intro hp K
  by_cases he:∃ i j:Single n,Haro.tray i j=K
  · obtain ⟨i,j,rfl⟩:=he
    rw [mixedPrice_tray]
    by_cases hn:(sourcePair b i j).1≠(sourcePair b i j).2
    · rw [if_pos hn]
      have hs:=h V hp (seenPair b i j)
      have hu:= signs_unit hs
        (parity (true,i) {(false,j)} * sourceSign b i j *
          parity (sourcePair b i j).1 {(sourcePair b i j).2})
        (by simp [norm_mul,sourceSign_norm,parity])
      convert hu using 1
      funext w
      rw [receiver,mixed_crumb_tray]
      unfold converted seenPair
      simp [port_eq,hn]
      ring
    · rw [if_neg hn]
      have hzero: (fun w:tangD n=>crumb
          (receiver b F (increment V w)).val (Haro.tray i j))=fun _=>0 := by
        funext w
        rw [receiver,mixed_crumb_tray]
        simp [converted,port_eq,not_ne_iff.mp hn]
      rw [hzero]
      exact Prism.hail (by simp)
  · have hzero: (fun w:tangD n=>crumb
          (receiver b F (increment V w)).val K)=fun _=>0 := by
        funext w
        rw [receiver,mixed_crumb]
        apply sum_eq_zero
        intro i _
        apply sum_eq_zero
        intro j _
        exact if_neg (fun e=>he ⟨i,j,e⟩)
      rw [hzero]
      have hp0:mixedPrice b k K=0 := by
        unfold mixedPrice
        apply sum_eq_zero
        intro i _
        apply sum_eq_zero
        intro j _
        exact if_neg (fun e=>he ⟨i,j,e.1⟩)
      rw [hp0]
      exact Prism.hail (by simp)

lemma receiver_neutral (b:Bool)(F:InkD n)(V:Pane n):Neutral (receiver b F V) := by
  intro c
  change paintR false false (phaseU (Single n) c)
    (Hest.boat (converted b (F V))) = Hest.boat (converted b (F V))
  rw [Hest.sailR]
  congr 1
  change (phaseU (Single n) c).val * converted b (F V) *
    star (phaseU (Single n) c).val = converted b (F V)
  simp [phaseU,Matrix.smul_mul,Matrix.mul_smul,Matrix.star_smul,smul_smul]


def flipEndpoint (b:Bool): (Single n×Single n) ≃ (Single n×Single n) where
  toFun p := if b then (p.1,flipSingle p.2) else (flipSingle p.1,p.2)
  invFun p := if b then (p.1,flipSingle p.2) else (flipSingle p.1,p.2)
  left_inv p := by cases b <;> simp [flipSingle_involutive]
  right_inv p := by cases b <;> simp [flipSingle_involutive]

lemma price_double {P:BudgetPoint}{o:Seat n}{h:ℝ}
    (b:Bool)(k:Finset (Dwell n)→ℝ)(hk:∀ K,0≤k K)(hh:0≤h):
    (∑ K:Finset (Dwell n),tariff P o h K*mixedPrice b k K) ≤
      2*(∑ K:Finset (Dwell n),tariff P o h K*k K) := by
  classical
  let f:Finset (Dwell n)→ℝ := fun K=>tariff P o h K*k K
  have hf:∀ K,0≤f K := fun K=>mul_nonneg (by unfold tariff; positivity) (hk K)
  have hsum:
      (∑ K:Finset (Dwell n),tariff P o h K*mixedPrice b k K) =
      ∑ i:Single n,∑ j:Single n,
        if (sourcePair b i j).1≠(sourcePair b i j).2 then
          f (seenPair b i j) else 0 := by
    unfold mixedPrice
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [sum_eq_single (Haro.tray i j)]
    · by_cases hn:(sourcePair b i j).1≠(sourcePair b i j).2
      · simp [hn,f,source_tariff b i j hn]
      · simp [hn]
    · intro K _ hne
      simp [Ne.symm hne]
    · simp
  rw [hsum]
  have he:
      (∑ i:Single n,∑ j:Single n,
        if (sourcePair b i j).1≠(sourcePair b i j).2 then f (seenPair b i j) else 0) =
      ∑ p:Single n×Single n, if p.1≠p.2 then f {(b,p.1),(b,p.2)} else 0 := by
    rw [←Fintype.sum_prod_type]
    apply Fintype.sum_equiv (flipEndpoint b) _ _
    intro p
    cases b <;> simp [flipEndpoint,sourcePair,seenPair]
  rw [he]
  have hsub:
      (∑ p:Single n×Single n, if p.1≠p.2 then f {(b,p.1),(b,p.2)} else 0) =
        ∑ p:SameTag.DistinctPair (Single n),f {(b,p.val.1),(b,p.val.2)} := by
    rw [←sum_filter]
    exact (sum_subtype _ (fun _=>by simp) _).symm
  rw [hsub,SameTag.ordered_price]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc
    _ = ∑ K∈univ.image (SameTag.labelPair (κ:=Single n) b),f K := by
      rw [sum_image (SameTag.labelPair_injective b).injOn]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _=>hf i)

lemma receiver_fitted {X:Hub n}{F:InkD n}
    (hf:∀ V,Flour (camp X.val.2) (F V).val)(b:Bool)(V:Pane n):
    Flour (camp X.val.2) (receiver b F V).val := by
  change Flour (camp X.val.2) (faceD true false (converted b (F V)))
  unfold faceD twinD
  apply Flour.sum
  intro i _
  apply Flour.sum
  intro j _
  by_cases hi:(true,i)∈camp X.val.2 ∧ (false,j)∈camp X.val.2
  · exact (Flour.putPut _ hi.1 hi.2).smul _
  · have hz:converted b (F V) i j=0 := by
      unfold converted
      rw [port_eq]
      split
      · simp
      · have hnot:seenPair b i j∉Wheat (camp X.val.2) := by
          intro he
          have hsub:seenPair b i j⊆camp X.val.2 := mem_powerset.mp (mem_filter.mp he).1
          apply hi
          have hleft:=hsub (mem_insert_self ..)
          have hright:=hsub (by simp [seenPair])
          cases b <;> simp [sourcePair,seenPair,camp,flipSingle] at * <;> tauto
        change sourceSign b i j * (_ * crumb (F V).val (seenPair b i j))=0
        rw [(hf V).door hnot]
        simp
    rw [hz,zero_smul]
    exact Flour.trivial

lemma receiver_measurable {F:InkD n} (hf:Measurable F)(b:Bool):
    Measurable (receiver b F) := by
  refine (Continuous.measurable ?_).comp hf
  have h:Continuous (converted (n:=n) b) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    unfold converted
    apply continuous_const.mul
    rw [show (fun A:Cipher n=>portB A.val (sourcePair b i j).1
        (sourcePair b i j).2)=fun A=>
        if (sourcePair b i j).1=(sourcePair b i j).2 then 0
        else parity (sourcePair b i j).1 {(sourcePair b i j).2}*
          crumb A.val (seenPair b i j) from funext fun A=>port_eq ..]
    split
    · exact continuous_const
    · exact continuous_const.mul ((continuous_apply ∅).comp
        ((continuous_apply (seenPair b i j)).comp continuous_subtype_val))
  exact Continuous.subtype_mk ((Pastry.twinC true false).comp h) _


-- The direct physical gauge intertwiner, in the actual original
-- Rock×Slot block order. No gauge averaging or arbitrary scalar source.
def block (A:Op (Single n))(x y:Rock n):Op SU.Slot :=
  Matrix.of fun i j=>A (x,i) (y,j)

lemma block_converted (u:Ket SU.Aux)(b:Bool)(A:Cipher n)(x y:Rock n):
    block (converted b A) x y =
      if b then Oath.SameTag.turnTrue (SU.Pair.fullM u) (mileT x y true true A)
      else Oath.SameTag.turnFalse (SU.Pair.fullM u) (mileT x y false false A) := by
  ext i j
  cases b
  · change signC i * portB A.val (false,x,flipC i) (false,y,j)=
      (SU.Pair.fullM u*mileT x y false false A) i j
    rw [Matrix.mul_apply,sum_eq_single (flipC i)]
    · rw [J_entry,if_pos (flipC_involutive i).symm,signC_flip]
      rfl
    · intro l _ hl
      have hn:i≠flipC l := fun e=>hl ((flipC_involutive l).symm.trans (congrArg flipC e).symm)
      simp [J_entry,hn]
    · simp
  · change signC j * portB A.val (true,x,i) (true,y,flipC j)=
      (mileT x y true true A*star (SU.Pair.fullM u)) i j
    rw [Matrix.mul_apply,sum_eq_single (flipC j)]
    · rw [Matrix.star_apply,J_entry,if_pos (flipC_involutive j).symm,signC_flip]
      simp [signC,mul_comm,mileT]
    · intro l _ hl
      have hn:j≠flipC l := fun e=>hl ((flipC_involutive l).symm.trans (congrArg flipC e).symm)
      simp [Matrix.star_apply,J_entry,hn]
    · simp

lemma block_tradew (g:Seat n→SU.E)(A:Op (Single n))(x y:Rock n):
    block ((tradew n g).val*A*star (tradew n g).val) x y =
      (SU.matter (g (node x.1))).val * block A x y *
      star (SU.matter (g (node y.1))).val := by
  ext i j
  simp only [block,Matrix.mul_apply,Matrix.of_apply]
  rw [Fintype.sum_prod_type,sum_eq_single y]
  · apply sum_congr rfl
    intro l _
    simp only [Matrix.star_apply,tradew,jump_apply,Equiv.refl_apply,if_pos rfl]
    rw [Fintype.sum_prod_type,sum_eq_single x]
    · congr 1
      apply sum_congr rfl
      intro k _
      simp [tradew,jump_apply]
    · intro z _ hz
      apply sum_eq_zero
      intro k _
      simp [tradew,jump_apply,hz,Ne.symm hz]
    · simp
  · intro z _ hz
    apply sum_eq_zero
    intro l _
    simp [Matrix.star_apply,tradew,jump_apply,hz,Ne.symm hz]
  · simp

lemma converted_gauge {u:Ket SU.Aux}(hu:‖u‖=1)(b:Bool)(g:Seat n→SU.E)(A:Cipher n):
    converted b (paintR false false (tradew n g) A)=
      (tradew n g).val*converted b A*star (tradew n g).val := by
  have hJ:= (SU.Pair.full_laws u hu).2.2
  obtain ⟨hJ1,hJ2⟩:=Unitary.mem_iff.mp hJ
  have he (x y:Rock n):block (converted b (paintR false false (tradew n g) A)) x y =
      block ((tradew n g).val*converted b A*star (tradew n g).val) x y := by
    rw [block_tradew,block_converted u,block_converted u]
    let U:=SU.matter (g (node x.1))
    let V:=SU.matter (g (node y.1))
    cases b
    · simp only [if_false]
      rw [iceB]
      change Oath.SameTag.turnFalse (SU.Pair.fullM u)
        (cc U.val * mileT x y false false A * (cc V.val)ᵀ) = _
      change Oath.SameTag.turnFalse (SU.Pair.fullM u)
        (U.val.map star * mileT x y false false A * (V.val.map star)ᵀ) = _
      exact Oath.SameTag.false_to_mixed _ _ _ _
        (Oath.SameTag.transposeUnitary U)
        (Oath.SameTag.Jc_invariant u (g (node x.1)))
    · simp only [if_true]
      rw [iceB]
      change Oath.SameTag.turnTrue (SU.Pair.fullM u)
        (U.val * mileT x y true true A * V.valᵀ) = _
      exact Oath.SameTag.true_to_mixed _ _ _ _ hJ1 hJ2
        (Unitary.mem_iff.mp V.property).1
        (Oath.SameTag.Jc_invariant u (g (node y.1)))
  ext ⟨x,i⟩ ⟨y,j⟩
  exact congrArg (fun M:Op SU.Slot=>M i j) (he x y)

lemma receiver_gauge {u:Ket SU.Aux}(hu:‖u‖=1)
    {F:InkD n}(h:∀ V g,F (gauge g V)=paintR false false (tradew n g) (F V))
    (b:Bool)(V:Pane n)(g:Seat n→SU.E):
    receiver b F (gauge g V) = paintR false false (tradew n g) (receiver b F V) := by
  unfold receiver
  rw [h,converted_gauge hu]
  change Hest.boat _ = paintR false false (tradew n g) (Hest.boat _)
  rw [Hest.sailR]
  rfl

/-- This theorem assembles the actual PressB fields from the original
even producer. The only separate argument is the direct gauge
intertwiner, whose finite-matrix proof is specified in the source note.
It is not a statement of the physical source being mixed. -/
lemma receiver_press {P:BudgetPoint}{X:Hub n}{F:InkD n}{h v:ℝ}
    (he:EvenSource.EvenPressB P X F h v)(hh:0≤h)(b:Bool)
    (hg:∀ V g,receiver b F (gauge g V)=
      paintR false false (tradew n g) (receiver b F V)):
    PressB P X (receiver b F) h (2*v) := by
  refine ⟨receiver_local he.term b,receiver_fitted he.fitted b,
    receiver_measurable he.measureV b,hg,receiver_neutral b F,?_⟩
  obtain ⟨k,hk,hbed,hprice⟩:=he.worth
  exact ⟨mixedPrice b k,mixedPrice_nonneg b k hk,receiver_bed hbed b,
    (price_double b k hk hh).trans (mul_le_mul_of_nonneg_left hprice (by norm_num))⟩


lemma receiver_press_actual {u:Ket SU.Aux}(hu:‖u‖=1)
    {P:BudgetPoint}{X:Hub n}{F:InkD n}{h v:ℝ}
    (he:EvenSource.EvenPressB P X F h v)(hh:0≤h)(b:Bool):
    PressB P X (receiver b F) h (2*v) :=
  receiver_press he hh b (fun V g=>receiver_gauge hu he.gaugeV b V g)

end YM.CF.Prism.SameTagRisk
