import YM.CF.Haro.Cargo
import ActualSameTagRatePrice
import ActualSameTagReturnP

/-! Full ordered mixed+charged input tariffs use one single physical
unordered-mask price, with no factor 2 or 3 loss. Candidate source. -/
set_option autoImplicit false
noncomputable section
namespace YM.CF.Oath.SameTag
open Function Finset Fock Pastry Scree Cube Lat Skye SU RG
open Haro Prism Prism.SameTagRisk
open scoped BigOperators Classical
variable {f:Side}
local notation "D" => Dwell f
local notation "I" => Single f

lemma sameRope (p:BudgetPoint)(o:Seat f)(h:ℝ)(b:Bool)
    (r s:Rock f)(i j:Slot)(hne:(r,i)≠(s,j)):
    tariff p o h ({(b,(r,i)),(b,(s,j))}:Finset D)=
      amt p.power o r s*h^2 := by
  have he:({(b,(r,i)),(b,(s,j))}:Finset D).card=2:=by simp [hne]
  unfold tariff
  rw [he]
  simp [endL,amt,posG]

def mixedImage : Finset (Finset D) :=
  univ.image (fun p:I×I=>Haro.tray p.1 p.2)

def chargedImage (b:Bool):Finset (Finset D) :=
  univ.image (Prism.SameTag.labelPair (κ:=I) b)

lemma charged_mixed_disjoint (b:Bool):Disjoint (chargedImage (f:=f) b) mixedImage := by
  apply disjoint_left.mpr
  intro K hK hM
  obtain ⟨p,_,rfl⟩:=mem_image.mp hK
  obtain ⟨⟨i,j⟩,_,he⟩:=mem_image.mp hM
  cases b
  · have h:(true,i)∈Prism.SameTag.labelPair false p:=he ▸ (by simp [Haro.tray])
    simp [Prism.SameTag.labelPair] at h
  · have h:(false,j)∈Prism.SameTag.labelPair true p:=he ▸ (by simp [Haro.tray])
    simp [Prism.SameTag.labelPair] at h

lemma charged_disjoint:
    Disjoint (chargedImage (f:=f) false) (chargedImage true) := by
  apply disjoint_left.mpr
  intro K hK hM
  obtain ⟨p,_,rfl⟩:=mem_image.mp hK
  obtain ⟨q,_,he⟩:=mem_image.mp hM
  have h:(true,q.val.1)∈Prism.SameTag.labelPair false p:=he ▸
    (by simp [Prism.SameTag.labelPair])
  simp [Prism.SameTag.labelPair] at h

lemma allInputPrice (P:BudgetPoint)(o:Seat f)(h:ℝ)(hh:0≤h)
    (k:Finset D→ℝ)(hk:∀ K,0≤k K):
    (∑ r:Rock f,∑ s:Rock f,amt P.power o r s*h^2*
      (crack k r s+(1/2:ℝ)*∑ b:Bool,rawCrack b k r s)) ≤
       ∑ K:Finset D,tariff P o h K*k K := by
  classical
  let F(K:Finset D):ℝ:=tariff P o h K*k K
  have hf:∀ K,0≤F K:=fun K=>mul_nonneg (by unfold tariff; positivity) (hk K)
  have hmix:(∑ r:Rock f,∑ s:Rock f,amt P.power o r s*h^2*crack k r s)=
      ∑ K∈mixedImage,F K := by
    unfold mixedImage
    rw [sum_image Haro.tray_in.injOn,Fintype.sum_prod_type]
    unfold crack
    simp_rw [Finset.mul_sum,Fintype.sum_prod_type,←Haro.rope P.power o _ _ _ _ h P rfl]
    simp [F,Haro.tray,Finset.sum_comm]
  have hc(b:Bool):(∑ r:Rock f,∑ s:Rock f,amt P.power o r s*h^2*rawCrack b k r s)=
      2*∑ K∈chargedImage b,F K := by
    unfold chargedImage
    rw [sum_image (Prism.SameTag.labelPair_injective b).injOn]
    rw [←Prism.SameTag.ordered_price b F]
    rw [←sum_subtype (univ.filter fun p:I×I=>p.1≠p.2)
      (fun p=>by simp) (fun p=>F {(b,p.1),(b,p.2)})]
    rw [sum_filter,Fintype.sum_prod_type]
    unfold rawCrack
    simp_rw [Finset.mul_sum,Fintype.sum_prod_type]
    simp only [Finset.sum_comm (s:=(univ:Finset Slot)) (t:=(univ:Finset (Rock f)))]
    apply sum_congr rfl
    intro r _
    apply sum_congr rfl
    intro s _
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    by_cases hn:(r,i)=(s,j)
    · simp [hn]
    · simp [hn,F,sameRope P o h b r s i j hn]
  simp_rw [mul_add,sum_add_distrib,mul_assoc,Finset.mul_sum]
  -- Reindex all Boolean/rock sums and retain the single physical
  -- tariff per unordered mask.
  rw [hmix]
  simp_rw [←Finset.mul_sum,Finset.sum_comm (s:=(univ:Finset Bool)),hc]
  have hsum:(∑ b:Bool,2*∑ K∈chargedImage (f:=f) b,F K)=
      2*((∑ K∈chargedImage (f:=f) false,F K)+(∑ K∈chargedImage (f:=f) true,F K)) := by
    rw [Finset.sum_bool]
    ring
  rw [hsum]
  have hdis:Disjoint (mixedImage (f:=f)) (chargedImage false ∪ chargedImage true) :=
    disjoint_union_right.mpr ⟨(charged_mixed_disjoint false).symm,
      (charged_mixed_disjoint true).symm⟩
  calc
    _ = ∑ K∈mixedImage ∪ (chargedImage false ∪ chargedImage true),F K := by
      rw [sum_union hdis,sum_union charged_disjoint]
      ring
    _ ≤ _ :=sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun K _ _=>hf K)
end YM.CF.Oath.SameTag
