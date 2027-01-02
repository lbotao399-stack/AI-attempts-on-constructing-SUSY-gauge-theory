import YM.CF.Oath.Eva
import YM.CF.Oath.Pol
import ActualSameTagKicks
import ActualSameTagOwnerPrice

/-! Full degree-two ordered opening, without the old pure_G elimination.
The physical rank map is linear in the actual exterior input; both
same-tag sectors retain half ordered multiplicity. Candidate source. -/
set_option autoImplicit false
noncomputable section
namespace YM.CF.Oath.SameTag
open Function Filter Metric Finset Fock Pastry Scree Skye Cube Lat
open Hake Haro Urn Matrix SU Scion Eire Sedge Feu Feu.Corset Stilo
open YM.CF.Oath
open scoped BigOperators Classical
variable {N P B:Side}{S:StepData (Domain N B) (Domain P B)}
local notation "D" => Dwell (mid P B)
local notation "Out" => Dwell (mid N B)
variable (Θ:Ride S→Weave (Single (mid P B)) (Single (mid N B)))
variable (A O:Ride S)

/-- Literal actual ranks linear map before its ordered-list argument. -/
def rankPoly : FC D→ₗ[ℂ] FC Out where
  toFun F:=reconL.symm (fun i=> if A≤i then issue (Θ i) F 1 else 0) O
  map_add' F G:=by
    rw [←Pi.add_apply,←map_add]
    congr 1
    funext i
    split_ifs <;> simp [map_add]
  map_smul' c F:=by
    rw [←Pi.smul_apply,←map_smul]
    congr 1
    funext i
    split_ifs <;> simp [map_smul]

lemma rankPoly_ranks (K:List D)(c:ℂ):
    rankPoly Θ A O (c • rollC put K)=ranks K A c Θ O := rfl

lemma rankPoly_poke (K:Finset D)(c:ℂ):
    rankPoly Θ A O (c • poke K)=ranks (rollP K) A c Θ O := rfl

-- The mask image of increasing pairs in the actual camp.
def increasingCamp (C:Finset D):Finset (D×D):=
  (C×ˢ C).filter fun p=>p.1<p.2

def degreeTwoCamp (C:Finset D):Finset (Finset D):=
  C.powerset.filter fun K=>K.card=2

lemma mask_image (C:Finset D):
    (increasingCamp C).image (fun p=>({p.1,p.2}:Finset D))=degreeTwoCamp C := by
  ext K
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,hp,rfl⟩:=mem_image.mp h
    obtain ⟨hC,hlt⟩:=mem_filter.mp hp
    obtain ⟨ha,hb⟩:=mem_product.mp hC
    simp [degreeTwoCamp,increasingCamp,ha,hb,ne_of_lt hlt]
  · intro h
    obtain ⟨hC,h2⟩:=mem_filter.mp h
    obtain ⟨a,b,hab,rfl⟩:=card_eq_two.mp h2
    have ha: a∈C:=mem_powerset.mp hC (by simp)
    have hb: b∈C:=mem_powerset.mp hC (by simp)
    rcases lt_or_gt_of_ne hab with hlt|hlt
    · exact mem_image.mpr ⟨(a,b),by simp [increasingCamp,ha,hb,hlt],rfl⟩
    · exact mem_image.mpr ⟨(b,a),by simp [increasingCamp,ha,hb,hlt],Finset.pair_comm _ _⟩

lemma mask_inj (C:Finset D):Set.InjOn
    (fun p:D×D=>({p.1,p.2}:Finset D)) (increasingCamp C : Set (D×D)) := by
  intro a ha b hb h
  have h1:= (mem_filter.mp ha).2
  have h2:= (mem_filter.mp hb).2
  have e1:a.1=b.1∨a.1=b.2:=by
    have hi:a.1∈({b.1,b.2}:Finset D):=h ▸ (by simp)
    simpa using hi
  have e2:a.2=b.1∨a.2=b.2:=by
    have hi:a.2∈({b.1,b.2}:Finset D):=h ▸ (by simp)
    simpa using hi
  rcases e1 with h1'|h1' <;> rcases e2 with h2'|h2'
  · exact False.elim ((ne_of_lt h1) (h1'.trans h2'.symm))
  · exact Prod.ext h1' h2'
  · exact False.elim ((not_lt_of_ge h2.le) (h1' ▸ h2' ▸ h1))
  · exact False.elim ((ne_of_lt h1) (h1'.trans h2'.symm))

lemma port_word (F:FC D)(a b:D)(h:a≠b):
    portB F a b • (put a*put b)=crumb F {a,b} • poke {a,b} := by
  have hp:poke {a,b}=parity a {b} • (put a*put b):=by
    unfold poke
    rw [Poly.tag_any (cane _) _ _ (by simp [h]),Poly.tag_once]
    rfl
  rw [port_eq,if_neg h,hp,smul_smul,mul_comm]

-- Diagonal terms vanish; reversed ordered entry contributes the same
-- exterior polynomial, so aggregate half ordered equals increasing.
lemma ordered_polynomial (C:Finset D)(F:FC D):
    (∑ K∈degreeTwoCamp C,crumb F K • poke K) =
    ∑ a∈C,∑ b∈C,((1/2:ℂ)*portB F a b) • (put a*put b) := by
  classical
  let h(p:D×D):FC D:=portB F p.1 p.2 • (put p.1*put p.2)
  have hsym(p:D×D):h (p.2,p.1)=h p:=by
    by_cases he:p.1=p.2
    · simp [h,he,Prism.SameTag.port_self]
    · rw [show h (p.2,p.1)=crumb F {p.2,p.1}•poke {p.2,p.1} from
        port_word F _ _ he.symm,
        show h p=crumb F {p.1,p.2}•poke {p.1,p.2} from port_word F _ _ he,
        Finset.pair_comm p.2 p.1]
  have hdiag(p:D×D)(he:p.1=p.2):h p=0:=by simp [h,he,Prism.SameTag.port_self]
  rw [←mask_image,Finset.sum_image (mask_inj C)]
  have hinc:∑ p∈increasingCamp C,crumb F {p.1,p.2} • poke {p.1,p.2}=
      ∑ p∈increasingCamp C,h p:=by
    apply sum_congr rfl
    intro p hp
    exact (port_word F _ _ (ne_of_lt (mem_filter.mp hp).2)).symm
  rw [hinc]
  let P:=C×ˢ C
  have hd:∑ p∈P,h p=∑ p∈increasingCamp C,h p+
      ∑ p∈P.filter (fun p=>p.2<p.1),h p:=by
    simp_rw [increasingCamp,←sum_filter]
    apply sum_congr rfl
    intro p _
    rcases lt_trichotomy p.1 p.2 with hh|hh|hh
    · simp [hh,not_lt_of_ge hh.le]
    · simp [hh,hdiag]
    · simp [hh,not_lt_of_ge hh.le]
  have hrev:∑ p∈P.filter (fun p=>p.2<p.1),h p=
      ∑ p∈increasingCamp C,h p := by
    apply sum_bij (fun p _=>(p.2,p.1))
    · intro p hp
      simpa [P,increasingCamp,and_comm,and_left_comm,and_assoc] using hp
    · intro p _ q _ e
      exact Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e)
    · intro p hp
      refine ⟨(p.2,p.1),?_,rfl⟩
      simpa [P,increasingCamp,and_comm,and_left_comm,and_assoc] using hp
    · intro p _
      exact (hsym p).symm
  rw [hrev] at hd
  have hhalf:(∑ p∈P,h p)=
      (2:ℂ) • (∑ p∈increasingCamp C,h p) := by rw [hd,two_smul]
  rw [←Finset.sum_product,show
    (∑ p∈P,((1/2:ℂ)*portB F p.1 p.2) • (put p.1*put p.2))=
      (1/2:ℂ) • ∑ p∈P,h p from by simp [h,Finset.smul_sum,smul_smul],
    hhalf,smul_smul]
  norm_num

/-- Actual physical ranks identity on the full even source. It needs
no numberV or global neutral source at all. -/
lemma lump_all_ordered (C:Finset D)(F:Cipher (mid P B))(R:Support (Domain N B))
    (Aeq:A=beamH R):
    lump (degreeTwoCamp C) (fun K=>crumb F.val K) Θ O R =
      ∑ a∈C,∑ b∈C,ranks [a,b] A ((1/2:ℂ)*portB F.val a b) Θ O := by
  subst A
  calc
    _ = rankPoly Θ (beamH R) O
      (∑ K∈degreeTwoCamp C,crumb F.val K • poke K) := by
      simp [lump,map_sum,rankPoly_poke]
    _ = rankPoly Θ (beamH R) O
      (∑ a∈C,∑ b∈C,((1/2:ℂ)*portB F.val a b) • (put a*put b)) := by
      rw [ordered_polynomial]
    _ = _ := by
      simp_rw [map_sum]
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro b _
      rw [←rankPoly_ranks Θ (beamH R) O]
      simp [rollC]


lemma ranks_port_swap (F:Cipher (mid P B))(a b:D):
    ranks [a,b] A (portB F.val a b) Θ O=
      ranks [b,a] A (portB F.val b a) Θ O := by
  by_cases hn:a=b
  · subst b; rfl
  · rw [←rankPoly_ranks Θ A O,←rankPoly_ranks Θ A O]
    congr 1
    simp only [rollC,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
    rw [port_word F.val _ _ hn,port_word F.val _ _ hn.symm,Finset.pair_comm b a]

lemma ranks_half_port (F:Cipher (mid P B))(a b:D):
    ranks [a,b] A ((1/2:ℂ)*portB F.val a b) Θ O=
      (1/2:ℂ) • ranks [a,b] A (portB F.val a b) Θ O := by
  rw [←rankPoly_ranks Θ A O,←rankPoly_ranks Θ A O,←map_smul,smul_smul]

lemma degreeTwo_wheat (C:Finset D):degreeTwoCamp C=perm_p (Wheat C) := by
  ext K
  simp [degreeTwoCamp,perm_p,Wheat,and_assoc]
  intro h
  omega

end YM.CF.Oath.SameTag
