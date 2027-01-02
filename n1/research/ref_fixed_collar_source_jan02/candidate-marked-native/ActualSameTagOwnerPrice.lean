import YM.CF.Oath.Kinks
import ActualSameTagOathAssembly
import ActualSameTagTriple

/-! Exact original root/owner receiver for equal-Bool entries. Price
each ordered pair once with half; repeated exterior index is zero.
Candidate source, not native-replayed. -/
set_option autoImplicit false
noncomputable section
namespace YM.CF.Oath.SameTag
open Function Filter Metric Finset Fock Pastry Skye Scree Cube Lat
open Eire Hake Haro Proa Urn SU
open scoped Topology BigOperators ContDiff Matrix
variable {N P B:Side}{S:StepData (Domain N B) (Domain P B)}
variable {G:Ratio (mid N B) (mid P B)}
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
variable {k:ℕ}{z:E}{c:ℝ}
local notation "I" => Single (mid N B)
local notation "D" => Dwell (mid N B)
local notation "RK" => Track (Ride S) (Raid D)
local notation "RF" => Track (Ride S) (FC D)

def samePair (b:Bool)(i j:I):Finset D := {(b,i),(b,j)}

def ownerPairPrice (b:Bool)(A:Ride S)(c:ℝ)(i j:I):RK :=
  if i=j then 0 else Oath.mintX A (c/2) (samePair b i j)

lemma half_pair_word (b:Bool)(i j:I)(hne:i≠j):
    put (b,i)*put (b,j)=parity (b,i) {(b,j)} • poke (samePair b i j) := by
  have h:poke (samePair b i j)=parity (b,i) {(b,j)} •
        (put (b,i)*put (b,j)) := by
    unfold samePair poke
    rw [Poly.tag_any (cane _) _ _ (by simp [hne]),Poly.tag_once]
    rfl
  rw [h,smul_smul,parity_sq,one_smul]

lemma scrollSame (y:E→ℂ)(b:Bool)(i j:I)(A O:Ride S)
    (h:A=O→Pence k y z c):
    Woody k (fun x=>(Pi.single A
      (((1/2:ℂ)*y x) • (put (b,i)*put (b,j))):RF) O)
      z (ownerPairPrice b A c i j O) := by
  by_cases he:i=j
  · subst j
    unfold ownerPairPrice
    simp only [if_pos rfl,put_sq,smul_zero,Pi.single_zero,Pi.zero_apply]
    exact Woody.empty _
  · unfold ownerPairPrice
    rw [if_neg he]
    let s:=parity (b,i) {(b,j)}
    have hs:‖s‖=1:=by simp [s,parity]
    have hv(t:A=O):Pence k (fun x=>(1/2:ℂ)*y x) z (c/2) := by
      convert (h t).σ (1/2:ℂ) using 1
      · ext x; rfl
      · norm_num
        ring
    refine (Woody.ride s (Oath.birth_i (c/2) (fun x=>(1/2:ℂ)*y x)
      (samePair b i j) A O z hv) hs).germ ?_
    filter_upwards with x
    rw [half_pair_word b i j he]
    simp only [Pi.single_apply,Pi.smul_apply]
    split_ifs
    · exact smul_comm s ((1/2:ℂ)*y x) _
    · simp

def lineSame (b:Bool)(i j:Rock (mid N B))(M:Op SU.Slot):FC D :=
  ∑ p:SU.Slot,∑ q:SU.Slot,
    ((1/2:ℂ)*M p q) • (put (b,(i,p))*put (b,(j,q)))

def billSame (b:Bool)(Qx:TailB→Support (Domain P B)→Toll (Iota G))
    (r s:Rock (mid P B))(A:Ride S)(ky:ℕ)(c:ℝ)
    (i j:Rock (mid N B))(X Y:Support (Domain P B)):RK :=
  ∑ p:SU.Slot,∑ q:SU.Slot,
    ownerPairPrice b (A⊔mark_l S ky X⊔mark_l S ky Y)
      (paintL G r i (Qx (true,b) X)*paintL G s j (Qx (true,b) Y)*c)
      (i,p) (j,q)

lemma remitSame (b:Bool)(Qx:TailB→Support (Domain P B)→Toll (Iota G))
    (r s:Rock (mid P B))(A:Ride S)(ky:ℕ)(c:ℝ)
    (i j:Rock (mid N B))(X Y:Support (Domain P B))(O:Ride S)(f:E→Op SU.Slot)
    (h:A⊔mark_l S ky X⊔mark_l S ky Y=O→∀ p q:SU.Slot,
      Pence k (fun x=>f x p q) z
        (paintL G r i (Qx (true,b) X)*paintL G s j (Qx (true,b) Y)*c)):
    Woody k (fun x=>(Pi.single (A⊔mark_l S ky X⊔mark_l S ky Y)
      (lineSame b i j (f x)):RF) O) z (billSame b Qx r s A ky c i j X Y O) := by
  have hp(p q:SU.Slot):=scrollSame (fun x=>f x p q) b (i,p) (j,q)
    (A⊔mark_l S ky X⊔mark_l S ky Y) O (fun t=>h t p q)
  unfold billSame
  simp only [Finset.sum_apply]
  refine (Woody.sumV (S:=univ) (fun p _=> Woody.sumV
    (S:=univ) (fun q _=>hp p q))).germ ?_
  filter_upwards with x
  simp only [lineSame,Finset.sum_apply,Pi.single_apply]
  split_ifs
  · rfl
  · simp

def ownerSame (b:Bool)(A:Ride S)(F:Rock (mid N B)→Rock (mid N B)→Op SU.Slot):RF :=
  Pi.single A (∑ i:Rock (mid N B),∑ j:Rock (mid N B),lineSame b i j (F i j))

def mapSame (b:Bool)(Qx:TailB→Support (Domain P B)→Toll (Iota G))
    (r s:Rock (mid P B))(A:Ride S)(ky:ℕ)(c:ℝ)
    (J:Finset (Support (Domain P B)×Support (Domain P B))):RK :=
  ∑ u∈J,∑ i:Rock (mid N B),∑ j:Rock (mid N B),
    billSame b Qx r s A ky c i j u.1 u.2

lemma begetsSame (b:Bool)(Qx:TailB→Support (Domain P B)→Toll (Iota G))
    (r s:Rock (mid P B))(A:Ride S)(ky:ℕ)(c:ℝ)
    (J:Finset (Support (Domain P B)×Support (Domain P B)))(O:Ride S)
    (F:Support (Domain P B)→Support (Domain P B)→E→
      Rock (mid N B)→Rock (mid N B)→Op SU.Slot)
    (h:∀ a∈J,A⊔mark_l S ky a.1⊔mark_l S ky a.2=O→∀ i j:Rock (mid N B),
      ∀ p q:SU.Slot,Pence k (fun x=>F a.1 a.2 x i j p q) z
        (paintL G r i (Qx (true,b) a.1)*paintL G s j (Qx (true,b) a.2)*c)):
    Woody k (fun x=>(∑ a∈J,ownerSame b
      (A⊔mark_l S ky a.1⊔mark_l S ky a.2) (F a.1 a.2 x)) O)
      z (mapSame b Qx r s A ky c J O) := by
  have ha(a:Support (Domain P B)×Support (Domain P B))(ha:a∈J)
      (i j:Rock (mid N B)):=
    remitSame b Qx r s A ky c i j a.1 a.2 O (fun x=>F a.1 a.2 x i j)
      (fun e p q=>h a ha e i j p q)
  have hb(a:Support (Domain P B)×Support (Domain P B))(ha':a∈J):
      Woody k (fun x=>ownerSame b
        (A⊔mark_l S ky a.1⊔mark_l S ky a.2) (F a.1 a.2 x) O)
      z ((∑ i:Rock (mid N B),∑ j:Rock (mid N B),
        billSame b Qx r s A ky c i j a.1 a.2) O) := by
    refine (Woody.sumV (S:=univ) (fun i _=>Woody.sumV
      (S:=univ) (fun j _=>ha a ha' i j))).germ ?_
    filter_upwards with x
    unfold ownerSame
    simp only [Finset.sum_apply,Pi.single_apply]
    split_ifs
    · rfl
    · simp
  unfold mapSame
  refine (Woody.sumV (fun a ha=>hb a ha)).germ ?_
  exact Eventually.of_forall fun x=> (Finset.sum_apply O J _).symm

end YM.CF.Oath.SameTag
