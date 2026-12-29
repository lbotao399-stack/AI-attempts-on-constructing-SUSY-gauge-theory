import Mathlib

/-! Original Pair §2 / Functional §2 common short lifted support.
All positions and path interiors are included. A connected chain of
ball centers with original cover radius b bounds coordinate spread;
short lift then injects into both P and larger A. -/
namespace XuGap
open scoped BigOperators
noncomputable section
abbrev OriginalLiftSite944 := Fin 4 → ℤ

def originalLiftReduce944 (n:ℕ) (x:OriginalLiftSite944):Fin 4→ZMod n:=
  fun i=>(x i:ZMod n)

theorem originalLiftNonzeroPeriod944 (n:ℕ) (z:ℤ) (h: (z:ZMod n)=0)
    (hz:|z|<(n:ℤ)):z=0:=by
  obtain ⟨k,hk⟩:=(ZMod.intCast_zmod_eq_zero_iff_dvd z n).mp h
  by_contra hn
  have hk0:k≠0:=by intro h0;apply hn;rw [hk,h0,mul_zero]
  have hk1:1≤|k|:=by have h:=abs_pos.mpr hk0;omega
  have hh:(n:ℤ)≤|(n:ℤ)*k|:=by
    rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg _)]
    exact le_mul_of_one_le_right (Int.natCast_nonneg _) hk1
  rw [hk] at hz
  omega

theorem originalLiftCommonInjective944 (n N:ℕ) (hn:n≤N)
    (x y:OriginalLiftSite944) (hdiam:∀ i,|x i-y i|<(n:ℤ)):
    (originalLiftReduce944 n x=originalLiftReduce944 n y↔x=y) ∧
    (originalLiftReduce944 N x=originalLiftReduce944 N y↔x=y):=by
  have h (k:ℕ) (hk:n≤k):
      originalLiftReduce944 k x=originalLiftReduce944 k y↔x=y:=by
    constructor
    · intro he
      funext i
      have hi:((x i:ℤ):ZMod k)=((y i:ℤ):ZMod k):=congrFun he i
      have hz:((x i-y i:ℤ):ZMod k)=0:=by
        push_cast
        rw [hi,sub_self]
      exact sub_eq_zero.mp (originalLiftNonzeroPeriod944 k _ hz
        ((hdiam i).trans_le (Int.ofNat_le.mpr hk)))
    · rintro rfl; rfl
  exact ⟨h n le_rfl,h N hn⟩

theorem originalLiftCoordinateChain944 (d:List ℤ) (b:ℤ)
    (h:∀ z∈d,|z|≤2*b):
    |d.sum|≤2*b*d.length:=by
  induction d with
  |nil=>simp
  |cons a p ih=>
    have ha:=h a (List.mem_cons_self)
    have hp:=ih (fun z hz=>h z (List.mem_cons_of_mem _ hz))
    simp only [List.sum_cons,List.length_cons,Int.natCast_add,Int.natCast_one]
    have he:|a+p.sum|≤|a|+|p.sum|:=abs_add_le _ _
    nlinarith [ha,hp]

theorem originalLiftSupportDiameter944 (b:ℤ) (hb:0≤b) (m:ℕ)
    (a c z:ℤ) (d:List ℤ) (hA:|a|≤b) (hC:|c|≤b)
    (hD:∀ v∈d,|v|≤2*b)
    (hlen : d.length + 1 ≤ m) (hz:z=a+d.sum+c):
    |z|≤2*b*m:=by
  rw [hz]
  have h₁:=originalLiftCoordinateChain944 d b hD
  have h₂:|a+d.sum+c|≤|a|+|d.sum|+|c|:=
    (abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)
  have hn:((d.length:ℕ):ℤ)+1≤ m :=by exact_mod_cast hlen
  nlinarith [h₁,h₂,mul_nonneg hb (show 0≤(m:ℤ)-(d.length:ℤ)-1 by linarith)]

#print axioms originalLiftNonzeroPeriod944
#print axioms originalLiftCommonInjective944
#print axioms originalLiftCoordinateChain944
#print axioms originalLiftSupportDiameter944
end
end XuGap
