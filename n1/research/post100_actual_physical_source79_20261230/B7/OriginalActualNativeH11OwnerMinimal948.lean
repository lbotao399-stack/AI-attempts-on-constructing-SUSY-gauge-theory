import XuGap.ActualFiniteSU2OverlapU01
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
set_option maxRecDepth 8000
set_option maxHeartbeats 500000
namespace XuGap.OriginalActualNativeH11OwnerMinimal948
open Finset ActualFiniteSU2OverlapU01
noncomputable section

abbrev CSite (n:ℕ) := Fin 4→ZMod n
abbrev Index := Fin 4→ℤ
abbrev Face (n:ℕ) := Site n × {p:Fin 4×Fin 4 // p.1<p.2}
abbrev TypedSeed (L n:ℕ) := Face (L*n)⊕(Link n⊕CSite n)

variable {L n:ℕ} [NeZero n] [NeZero (L*n)]

def orig (x:Site n) : CSite n := fun i=>ZMod.finEquiv n (coord x i)

def cell (x:Site (L*n)) : CSite n :=
  fun i=>((((((orig x i).val+(L-1)/2)/L):ℕ)):ZMod n)

def seedSites : TypedSeed L n→Finset (CSite n)
  | .inl p=>{cell p.1,cell (advance p.1 p.2.val.1),cell (advance p.1 p.2.val.2),
      cell (advance (advance p.1 p.2.val.1) p.2.val.2)}
  | .inr (.inl e)=>{orig e.1,orig (advance e.1 e.2)}
  | .inr (.inr x)=>{x}

def shift (x:CSite n) (u:Index) : CSite n := fun i=>x i+(u i:ZMod n)

omit [NeZero n] in
theorem shift_add (x:CSite n) (u v:Index) : shift (shift x u) v=shift x (u+v) := by
  funext i
  simp [shift,Int.cast_add,add_assoc]

omit [NeZero n] in
theorem shift_zero (x:CSite n) : shift x 0=x := by funext i; simp [shift]

def boxOff (r:ℕ) (z:Fin 4→Fin (2*r+1)) : Index := fun i=>(z i).val-r

def ball (r:ℕ) (x:CSite n) : Finset (CSite n) := by
  classical
  exact univ.image (fun z:Fin 4→Fin (2*r+1)=>shift x (boxOff r z))

omit [NeZero n] in
theorem lift_ball (r:ℕ) (x y:CSite n) (h:y∈ball r x) :
    ∃ u:Index,shift x u=y ∧ ∀ i,|u i|≤(r:ℤ) := by
  classical
  obtain ⟨z,_,hz⟩:=Finset.mem_image.mp h
  refine ⟨boxOff r z,hz,?_⟩
  intro i
  unfold boxOff
  apply abs_le.mpr
  have hh: (z i).val<2*r+1 := (z i).isLt
  omega

omit [NeZero n] in
theorem ball_lift (r:ℕ) (x:CSite n) (u:Index) (h:∀ i,|u i|≤(r:ℤ)) :
    shift x u∈ball r x := by
  classical
  let z (i:Fin 4):Fin (2*r+1):=⟨(u i+(r:ℤ)).toNat,by
    have hh:=abs_le.mp (h i)
    have hp:0≤u i+(r:ℤ):=by omega
    have ht:=Int.toNat_of_nonneg hp
    omega⟩
  have he:boxOff r z=u:=by
    funext i
    unfold boxOff z
    have hh:=abs_le.mp (h i)
    have hp:0≤u i+(r:ℤ):=by omega
    rw [Int.toNat_of_nonneg hp]
    omega
  exact Finset.mem_image.mpr ⟨z,Finset.mem_univ _,by rw [he]⟩

omit [NeZero n] in
theorem ball_overlap (b d:ℕ) (x y z:CSite n) (hx:z∈ball b x) (hy:z∈ball d y) :
    y∈ball (b+d) x := by
  obtain ⟨u,hu,hb⟩:=lift_ball b x z hx
  obtain ⟨v,hv,hd⟩:=lift_ball d y z hy
  have he:shift x (u-v)=y:=by
    calc
      _=shift (shift x u) (-v):=by rw [shift_add,sub_eq_add_neg]
      _=shift (shift y v) (-v):=by rw [hu,hv]
      _=y:=by rw [shift_add,add_neg_cancel,shift_zero]
  rw [←he]
  apply ball_lift
  intro i
  change |u i-v i|≤((b+d:ℕ):ℤ)
  rw [Nat.cast_add]
  have hh:|u i-v i|≤|u i|+|v i|:=by simpa using abs_sub_le (u i) (0:ℤ) (v i)
  exact hh.trans (add_le_add (hb i) (hd i))

def pad (r:ℕ) (S:Finset (CSite n)) : Finset (CSite n) :=
  S.biUnion (ball r)

def allSeedSites (S:Finset (TypedSeed L n)) : Finset (CSite n) := S.biUnion seedSites

def ends (e:Link (L*n)) : CSite n×CSite n := (cell e.1,cell (advance e.1 e.2))

def active (r:ℕ) (S:Finset (TypedSeed L n)) (tree:Finset (Link (L*n))) :
    Finset (Link (L*n)) := by
  classical
  exact univ.filter fun e=>e∉tree ∧ (ends e).1∉pad (10*r) (allSeedSites S) ∧
    (ends e).2∉pad (10*r) (allSeedSites S)

def frozen (r:ℕ) (S:Finset (TypedSeed L n)) (tree:Finset (Link (L*n))) :
    Finset (Link (L*n)) := by
  classical
  exact univ.filter fun e=>e∉tree ∧ ((ends e).1∈pad (10*r) (allSeedSites S) ∨
    (ends e).2∈pad (10*r) (allSeedSites S))

theorem nonTree_inactive_frozen (r:ℕ) (S:Finset (TypedSeed L n)) (tree:Finset (Link (L*n)))
    (e:Link (L*n)) (hnt:e∉tree) (ha:e∉active r S tree) : e∈frozen r S tree := by
  classical
  simp [active] at ha
  simp [frozen]
  tauto

/-- Actual original potential row's one frozen coordinate supplies
one genuine typed H11 seed. All physical endpoints retained. -/
theorem frozen_rowH11 (r:ℕ) (S:Finset (TypedSeed L n)) (tree:Finset (Link (L*n)))
    (e:Link (L*n)) (a:CSite n) (hf:e∈frozen r S tree)
    (h1:(ends e).1∈ball r a) (h2:(ends e).2∈ball r a) :
    ∃ σ∈S,a∈pad (11*r) (seedSites σ) := by
  classical
  simp [frozen] at hf
  have hh (y:CSite n) (hy:y∈ball r a) (hs:y∈pad (10*r) (allSeedSites S)) :
      ∃ σ∈S,a∈pad (11*r) (seedSites σ) := by
    obtain ⟨x,hx,hxy⟩:=Finset.mem_biUnion.mp hs
    obtain ⟨σ,hσ,hxσ⟩:=Finset.mem_biUnion.mp hx
    refine ⟨σ,hσ,Finset.mem_biUnion.mpr ⟨x,hxσ,?_⟩⟩
    rw [show 11*r=10*r+r by omega]
    exact ball_overlap _ _ x a y hxy hy
  exact hf.2.elim (hh _ h1) (hh _ h2)

theorem omitted_rowH11 (r:ℕ) (S:Finset (TypedSeed L n)) (tree:Finset (Link (L*n)))
    (p:Finset (Link (L*n))) (a:CSite n)
    (hnear:∀ e∈p,(ends e).1∈ball r a ∧ (ends e).2∈ball r a)
    (hne:∃ e∈p,e∉tree) (homit:Disjoint p (active r S tree)) :
    ∃ σ∈S,a∈pad (11*r) (seedSites σ) := by
  obtain ⟨e,he,hnt⟩:=hne
  obtain ⟨h1,h2⟩:=hnear e he
  exact frozen_rowH11 r S tree e a
    (nonTree_inactive_frozen r S tree e hnt (fun ha=>Finset.disjoint_left.mp homit he ha)) h1 h2

end
end XuGap.OriginalActualNativeH11OwnerMinimal948
#print axioms XuGap.OriginalActualNativeH11OwnerMinimal948.ball_overlap
#print axioms XuGap.OriginalActualNativeH11OwnerMinimal948.nonTree_inactive_frozen
#print axioms XuGap.OriginalActualNativeH11OwnerMinimal948.omitted_rowH11
