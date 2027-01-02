import ActualSameTagMassRead
/-! One actual local charged mass template at each doubled fermion root.
Native proof candidate. -/
set_option autoImplicit false
noncomputable section
namespace YM.CF.Haro.Charged
open Matrix Finset Fock Pastry Scree Prism Haro Cube Lat Lattice Tap
open scoped BigOperators Matrix Classical Kronecker
open YM.CF.Tap.Charged YM.CF.Scree.EvenSource
variable {n:Side}
def massHub (x:Site n):Hub n:=⟨(node x,{node x}),by simp⟩
def fiberSlot (x:Site n)(i:coneA SU.Slot):Single n:=((x,i.1),i.2)
def massPairs:Finset (coneA SU.Slot×coneA SU.Slot):=univ.filter fun z=>z.1<z.2
def massMask (x:Site n)(b:Bool)(z:coneA SU.Slot×coneA SU.Slot):
    Finset (Dwell n):={(b,fiberSlot x z.1),(b,fiberSlot x z.2)}
def massCoeff (x:Site n)(b:Bool)(z:coneA SU.Slot×coneA SU.Slot):ℂ:=
    (if b then 1 else -1)*pairOnFiber z.1 z.2*
      parity (b,fiberSlot x z.1) {(b,fiberSlot x z.2)}
def massMonom (x:Site n)(b:Bool)(z:coneA SU.Slot×coneA SU.Slot):FC (Dwell n):=
  massCoeff x b z • poke (massMask x b z)
lemma massMask_wheat (x:Site n)(b:Bool)(z:coneA SU.Slot×coneA SU.Slot)(hz:z∈massPairs):
    massMask x b z∈Wheat (camp ({node x}:Support (More n))):=by
  have hne:z.1≠z.2:=ne_of_lt (mem_filter.mp hz).2
  have he:fiberSlot x z.1≠fiberSlot x z.2:=by
    intro H
    apply hne
    exact Prod.ext (congrArg (fun w:Single n=>w.1.2) H) (congrArg Prod.snd H)
  simp [Wheat,massMask,camp,fiberSlot,he]
def massAt (x:Site n):Cipher n:=
  ⟨∑ b:Bool,∑ z∈massPairs,massMonom x b z,
    Flour.sum univ fun b _=>Flour.sum massPairs fun z hz=>
      ((Flour.point (massMask_wheat x b z hz)).lift (subset_univ _)).smul _⟩
lemma massAt_support (x:Site n):
    Flour (camp ({node x}:Support (More n))) (massAt x).val:=
  Flour.sum univ fun b _=>Flour.sum massPairs fun z hz=>
    (Flour.point (massMask_wheat x b z hz)).smul _
def massBank:RegBudget n:=fun i _=>∑ x:Site n,if i=massHub x then massAt x else 0
lemma massHub_inj:Function.Injective (@massHub n):=by
  intro x y h
  exact node_injective (congrArg (fun H:Hub n=>H.val.1) h)
lemma massBank_at (x:Site n)(V:Pane n):
    massBank (massHub x) V=massAt x:=by
  unfold massBank
  rw [sum_eq_single x]
  · simp
  · intro y _ hy
    exact if_neg (fun h=>hy ((massHub_inj h).symm))
  · simp
lemma massBank_off (i:Hub n)(hi:∀ x:Site n,i≠massHub x)(V:Pane n):
    massBank i V=0:=by
  unfold massBank
  exact sum_eq_zero fun x _=>if_neg (hi x)
lemma massBank_const (i:Hub n)(V U:Pane n):massBank i V=massBank i U:=rfl

-- Each monomial is one unordered mask canonicalized by the actual port parity.
-- Its coefficient is not a new exterior convention.
lemma massMask_inj (x:Site n)(b:Bool):
    Set.InjOn (massMask x b) (↑massPairs:Set (coneA SU.Slot×coneA SU.Slot)):=by
  rintro ⟨i,j⟩ hi ⟨k,l⟩ hk H
  have hmem(a:coneA SU.Slot)(d:coneA SU.Slot×coneA SU.Slot):
      (b,fiberSlot x a)∈massMask x b d ↔ fiberSlot x a=fiberSlot x d.1∨fiberSlot x a=fiberSlot x d.2:=by
    simp [massMask]
  have h₁:= (hmem i (k,l)).mp (H ▸ (by simp [massMask]))
  have h₂:= (hmem j (k,l)).mp (H ▸ (by simp [massMask]))
  have hf:Function.Injective (fiberSlot x):=by
    intro a b q
    exact Prod.ext (congrArg (fun w:Single n=>w.1.2) q) (congrArg Prod.snd q)
  have hii:i<j:=(mem_filter.mp hi).2
  have hkk:k<l:=(mem_filter.mp hk).2
  rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂ <;>
    have h₁:=hf h₁ <;> have h₂:=hf h₂ <;> first|exact Prod.ext h₁ h₂|omega

lemma massAt_crumb (x:Site n)(b:Bool)(z:coneA SU.Slot×coneA SU.Slot)
    (hz:z∈massPairs):
    crumb (massAt x).val (massMask x b z)=massCoeff x b z:=by
  unfold massAt
  simp only [crumb_sum,massMonom,crumb_scale,chip]
  rw [sum_eq_single b]
  · rw [sum_eq_single z]
    · simp
    · intro w hw hne
      rw [if_neg (fun h=>hne ((massMask_inj x b hw hz h.symm))),mul_zero]
    · exact fun h=>False.elim (h hz)
  · intro tag _ htag
    apply sum_eq_zero
    intro w hw
    have hne:massMask x b z≠massMask x tag w:=by
      intro h
      have hh:(b,fiberSlot x z.1)∈massMask x tag w:=h ▸ (by simp [massMask])
      have H:b=tag:=by
        simp only [massMask,mem_insert,mem_singleton,Prod.mk.injEq] at hh
        exact hh.elim And.left And.left
      exact htag H.symm
    rw [if_neg hne,mul_zero]
  · simp
lemma massAt_read_ordered(x:Site n)(b:Bool)(i j:coneA SU.Slot)(hij:i<j):
    samePair b (massAt x) (fiberSlot x i) (fiberSlot x j)=
      (if b then 1 else -1)*pairOnFiber i j:=by
  unfold samePair
  rw [Matrix.of_apply,port_eq,if_neg]
  swap
  · intro H
    have he:fiberSlot x i=fiberSlot x j:=congrArg Prod.snd H
    exact ne_of_lt hij (Prod.ext (congrArg (fun w:Single n=>w.1.2) he) (congrArg Prod.snd he))
  change parity (b,fiberSlot x i) {(b,fiberSlot x j)}*
      crumb (massAt x).val (massMask x b (i,j))=_
  rw [massAt_crumb x b (i,j) (mem_filter.mpr ⟨mem_univ _,hij⟩),massCoeff]
  have hP:parity (b,fiberSlot x i) {(b,fiberSlot x j)}*
      parity (b,fiberSlot x i) {(b,fiberSlot x j)}=1:=by simp [parity,←mul_pow]
  calc
    _ = ((if b then 1 else -1)*pairOnFiber i j)*
      (parity (b,fiberSlot x i) {(b,fiberSlot x j)}*
      parity (b,fiberSlot x i) {(b,fiberSlot x j)}):=by ring
    _ = _:=by rw [hP,mul_one]
lemma massAt_read(x:Site n)(b:Bool)(i j:coneA SU.Slot):
    samePair b (massAt x) (fiberSlot x i) (fiberSlot x j)=
      (if b then 1 else -1)*pairOnFiber i j:=by
  rcases lt_trichotomy i j with h|rfl|h
  · exact massAt_read_ordered x b i j h
  · have H:=Matrix.ext_iff.mp pairOnFiber_trans i i
    simp only [Matrix.transpose_apply,Matrix.neg_apply] at H
    have hz:pairOnFiber i i=0:=by linear_combination H/2
    simp [samePair,port_eq,hz]
  · have H:=Matrix.ext_iff.mp pairOnFiber_trans j i
    simp only [Matrix.transpose_apply,Matrix.neg_apply] at H
    rw [show samePair b (massAt x) (fiberSlot x i) (fiberSlot x j)=
      -samePair b (massAt x) (fiberSlot x j) (fiberSlot x i) from ort ..,
      massAt_read_ordered x b j i h,H]
    ring
end YM.CF.Haro.Charged
