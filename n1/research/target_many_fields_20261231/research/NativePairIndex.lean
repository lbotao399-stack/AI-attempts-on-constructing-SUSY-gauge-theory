import XuGap.ActualU2OccupiedWardOperators
import ActualLinkedWardMatrix
import Mathlib.Data.List.NodupEquivFin
set_option linter.unnecessarySeqFocus false
namespace Step17Source.Occupied.NativePair
noncomputable section
open scoped Matrix BigOperators
open Equiv Equiv.Perm XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualU2PairParticleHole XuGap.ActualU2FieldExteriorRepresentation
open XuGap.ActualU2PhysicalTopFunctional XuGap.ActualU2OccupiedWardOperators
open Step17Source.Occupied.Native Step17Source.Occupied.Reindex
abbrev PairIndex (p:ℕ):=Fin p × Fin 2
def pairMatrix (b:Fin r→ℂ) : Matrix (PairIndex r) (PairIndex r) ℂ :=
  fun i j => if i.1=j.1 then
    if i.2=0 ∧ j.2=1 then b i.1 else if i.2=1 ∧ j.2=0 then -b i.1 else 0
    else 0

/-- A permutation mapping entire prescribed pairs to prescribed pairs has a
base permutation and one internal two-slot permutation per pair. -/
def pairSlot : Fin 6 × Fin 2 ≃ Fin 4 × Fin 3 :=
  (Equiv.prodCongr ((finProdFinEquiv (m:=2) (n:=3)).symm : Fin 6 ≃ Fin 2×Fin 3) (Equiv.refl _)).trans
    ((Equiv.prodAssoc (Fin 2) (Fin 3) (Fin 2)).trans
      ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm (Fin 3) (Fin 2))).trans
        ((Equiv.prodAssoc (Fin 2) (Fin 2) (Fin 3)).symm.trans
          (Equiv.prodCongr (finProdFinEquiv (m:=2) (n:=2)) (Equiv.refl _)))))

def localPairPerm : Equiv.Perm (Fin 12) :=
  ((finProdFinEquiv (m:=6) (n:=2)).symm : Fin 12 ≃ Fin 6 × Fin 2).trans (pairSlot.trans (finProdFinEquiv (m:=4) (n:=3)))

theorem localPairPerm_explicit : localPairPerm =
    (Equiv.swap 1 2 * Equiv.swap 1 4 * Equiv.swap 1 3) *
    (Equiv.swap 7 8 * Equiv.swap 7 10 * Equiv.swap 7 9) := by
  ext i
  fin_cases i <;> decide

theorem localPairPerm_even : sign localPairPerm=1 := by
  rw [localPairPerm_explicit]
  simp only [map_mul,sign_swap (by decide : (1:Fin 12)≠2),sign_swap (by decide : (1:Fin 12)≠4),
    sign_swap (by decide : (1:Fin 12)≠3),sign_swap (by decide : (7:Fin 12)≠8),
    sign_swap (by decide : (7:Fin 12)≠10),sign_swap (by decide : (7:Fin 12)≠9)]
  simp

def localPairWeight (c:Fin 6) : ℂ := if c.val<3 then -1 else 1

theorem localPairWeight_prod : (∏ c:Fin 6, localPairWeight c)= -1 := by
  simp [Fin.prod_univ_succ,localPairWeight]

abbrev Vcount (n:ℕ) := n*(n*(n*n))
abbrev pairCount (n:ℕ) := Vcount n*6

theorem pairCount_twice (n:ℕ) : pairCount n*2=slotCount n := by
  unfold pairCount Vcount slotCount
  ring

def pairCanonical (n:ℕ) : PairIndex (pairCount n) ≃ Fin (slotCount n) :=
  (finProdFinEquiv (m:=pairCount n) (n:=2)).trans (finCongr (pairCount_twice n))

def pairToSlot (n:ℕ) : PairIndex (pairCount n) ≃ Slot n :=
  (Equiv.prodCongr (finProdFinEquiv (m:=Vcount n) (n:=6)).symm (Equiv.refl _)).trans
    ((Equiv.prodAssoc (Fin (Vcount n)) (Fin 6) (Fin 2)).trans
      (Equiv.prodCongr (siteOrder n).symm pairSlot))

def pairWeight (n:ℕ) (j:Fin (pairCount n)) : ℂ :=
  localPairWeight ((finProdFinEquiv (m:=Vcount n) (n:=6)).symm j).2

def chargePairPerm (n:ℕ) : Equiv.Perm (Fin (slotCount n)) :=
  (pairCanonical n).symm.trans ((pairToSlot n).trans (slotOrder n))

theorem chargePairPerm_block (n:ℕ) : chargePairPerm n =
    (finProdFinEquiv (m:=Vcount n) (n:=12)).permCongr (prodCongrRight (fun _ : Fin (Vcount n)=>localPairPerm)) := by
  apply Equiv.ext
  intro i
  obtain ⟨⟨j,k⟩,rfl⟩ := (pairCanonical n).surjective i
  obtain ⟨⟨s,c⟩,rfl⟩ := (finProdFinEquiv (m:=Vcount n) (n:=6)).surjective j
  have he : pairCanonical n (finProdFinEquiv (s,c),k) =
      finProdFinEquiv (m:=Vcount n) (n:=12) (s,finProdFinEquiv (c,k)) := by
    apply Fin.ext
    simp [pairCanonical,finProdFinEquiv]
    ring
  unfold chargePairPerm
  simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
  rw [he]
  change slotOrder n (pairToSlot n (finProdFinEquiv (s,c),k)) = _
  simp [pairToSlot,slotOrder,localPairPerm,Equiv.permCongr_apply]
  change _ = (finProdFinEquiv (m:=Vcount n) (n:=12))
    ((prodCongrRight (fun _ : Fin (Vcount n)=>localPairPerm))
      ((finProdFinEquiv (m:=Vcount n) (n:=12)).symm (finProdFinEquiv (s,finProdFinEquiv (c,k)))))
  rw [Equiv.symm_apply_apply]
  simp [localPairPerm]
  rfl

theorem chargePairPerm_even (n:ℕ) : sign (chargePairPerm n)=1 := by
  rw [chargePairPerm_block]
  calc
    _ = sign (prodCongrRight (fun _ : Fin (Vcount n)=>localPairPerm)) := sign_permCongr _ _
    _ = _ := by rw [sign_prodCongrRight]; simp [localPairPerm_even]

def nativePlus (n:ℕ) (a:Fin (pairCount n)):Bool := decide (pairWeight n a=(-1:ℂ))
theorem native_chir_sign (n:ℕ) (a:Fin (pairCount n)):
    chirSign (nativePlus n a)= -pairWeight n a := by
  unfold nativePlus chirSign pairWeight localPairWeight
  split_ifs <;> norm_num at *
theorem local_pair_chir (c:Fin 6) (k:Fin 2) :
    gradingSpin (pairSlot (c,k)).1 (pairSlot (c,k)).1= -localPairWeight c := by
  fin_cases c <;> fin_cases k <;> norm_num [pairSlot,finProdFinEquiv,Equiv.prodAssoc,Equiv.prodComm,gradingSpin,localPairWeight]
theorem native_pair_chir_diagonal (n:ℕ) (i:PairIndex (pairCount n)) :
    (chir:Op n) ((pairToSlot n) i) ((pairToSlot n) i)=chirSign (nativePlus n i.1) := by
  rcases i with ⟨a,k⟩
  obtain ⟨⟨s,c⟩,rfl⟩:=(finProdFinEquiv (m:=Vcount n) (n:=6)).surjective a
  rw [native_chir_sign]
  simp only [chir,liftSpin,pairToSlot,Equiv.trans_apply,Equiv.prodCongr_apply,
    Equiv.symm_apply_apply,Equiv.prodAssoc_apply,pairWeight]
  simpa [Prod.map] using local_pair_chir c k

variable {n:ℕ}
def pairNative (A:Op n):PVec (pairCount n)→ₗ[ℂ]PVec (pairCount n) :=
  Matrix.mulVecLin (Matrix.reindex (pairToSlot n).symm (pairToSlot n).symm A)
theorem pairNative_apply (A:Op n) (v:PVec (pairCount n)) (i:PairSlot (pairCount n)):
    pairNative A v i = ∑ j,A (pairToSlot n i) (pairToSlot n j)*v j := rfl
theorem pairNative_one : pairNative (1:Op n)=LinearMap.id := by
  apply LinearMap.ext
  intro v
  funext i
  rw [pairNative_apply]
  simp [Matrix.one_apply] 
theorem pairNative_sub (A B:Op n):pairNative (A-B)=pairNative A-pairNative B := by
  apply LinearMap.ext
  intro v
  funext i
  simp [pairNative_apply,sub_mul,Finset.sum_sub_distrib]
theorem pairNative_neg (A:Op n):pairNative (-A)= -pairNative A := by
  apply LinearMap.ext
  intro v
  funext i
  simp [pairNative_apply]
theorem pairNative_mul (A B:Op n):pairNative (A*B)=(pairNative A).comp (pairNative B) := by
  apply LinearMap.ext
  intro v
  change (Matrix.reindex (pairToSlot n).symm (pairToSlot n).symm (A*B)) *ᵥ v =
    (Matrix.reindex (pairToSlot n).symm (pairToSlot n).symm A) *ᵥ ((Matrix.reindex (pairToSlot n).symm (pairToSlot n).symm B) *ᵥ v)
  rw [Matrix.mulVec_mulVec]
  change ((A*B).submatrix (pairToSlot n) (pairToSlot n)) *ᵥ v=
    (A.submatrix (pairToSlot n) (pairToSlot n)*B.submatrix (pairToSlot n) (pairToSlot n))*ᵥ v
  rw [Matrix.submatrix_mul_equiv A B (pairToSlot n) (pairToSlot n) (pairToSlot n)]
theorem localJ_entry (c d:Fin 6) (k l:Fin 2):
    (if (pairSlot (c,k)).2=(pairSlot (d,l)).2 then spinJ (pairSlot (c,k)).1 (pairSlot (d,l)).1 else 0)=
      pairMatrix (fun _ : Fin 6 => (1:ℂ)) (c,k) (d,l) := by
  fin_cases c <;> fin_cases d <;> fin_cases k <;> fin_cases l <;>
    norm_num [pairSlot,finProdFinEquiv,Equiv.prodAssoc,Equiv.prodComm,pairMatrix,spinJ] <;> (first | rfl | decide)

variable (N : ℕ+)
theorem native_pairJ_entry (i j:PairSlot (pairCount N.val)):
    (J N) (pairToSlot N.val i) (pairToSlot N.val j)=pairMatrix (fun _=>1) i j := by
  rcases i with ⟨a,k⟩
  rcases j with ⟨b,l⟩
  obtain ⟨⟨s,c⟩,rfl⟩:=(finProdFinEquiv (m:=Vcount N.val) (n:=6)).surjective a
  obtain ⟨⟨t,d⟩,rfl⟩:=(finProdFinEquiv (m:=Vcount N.val) (n:=6)).surjective b
  by_cases h:s=t
  · subst t
    simp only [J,liftSpin,pairToSlot,Equiv.trans_apply,Equiv.prodCongr_apply,
      Equiv.symm_apply_apply,Equiv.prodAssoc_apply,Prod.map]
    simpa [pairMatrix] using localJ_entry c d k l
  · have hst:(siteOrder N.val).symm s≠(siteOrder N.val).symm t:=fun e=>h ((siteOrder N.val).symm.injective e)
    have hab:finProdFinEquiv (s,c)≠finProdFinEquiv (t,d):=fun e=>h (congrArg Prod.fst (finProdFinEquiv.injective e))
    simp [J,liftSpin,pairToSlot,Prod.map,hst,pairMatrix,hab]
theorem pairNative_J : pairNative (J N)=pairJ := by
  apply LinearMap.ext
  intro v
  funext i
  rw [pairNative_apply]
  simp only [native_pairJ_entry N]
  change (∑ j, pairMatrix (fun _ : Fin (pairCount N.val)=>1) i j*v j)=pairSign i.2*v (partner i)
  rcases i with ⟨a,b⟩
  fin_cases b <;>
    simp [pairMatrix,partner,pairSign,Fintype.sum_prod_type,Fin.sum_univ_two]
theorem chir_offdiag (i j:Slot N.val) (h:i≠j):(chir:Op N.val) i j=0 := by
  rcases i with ⟨x,a,b⟩
  rcases j with ⟨y,c,d⟩
  by_cases hx:x=y <;> by_cases hb:b=d
  · subst y; subst d
    have hne:a≠c:=fun he=>h (by subst c; rfl)
    fin_cases a <;> fin_cases c <;> simp [chir,liftSpin,gradingSpin] at *
  · simp [chir,liftSpin,hb]
  · simp [chir,liftSpin,hx]
  · simp [chir,liftSpin,hx]
theorem pairNative_plus : pairNative (chirPlus N)=plusProjection (nativePlus N.val) := by
  apply LinearMap.ext
  intro v
  funext i
  rw [pairNative_apply]
  rw [Finset.sum_eq_single i]
  · unfold chirPlus
    simp only [Matrix.smul_apply,Matrix.add_apply,Matrix.one_apply_eq]
    rw [native_pair_chir_diagonal]
    change ((1/2:ℂ) • (1+chirSign (nativePlus N.val i.1)))*v i=(if nativePlus N.val i.1 then v i else 0)
    by_cases h:nativePlus N.val i.1=true <;> simp [chirSign,h] <;> ring
  · intro j _ hij
    have hh:(pairToSlot N.val i)≠(pairToSlot N.val j):=fun he=>hij.symm ((pairToSlot N.val).injective he)
    simp [chirPlus,Matrix.one_apply,hh,chir_offdiag N _ _ hh]
  · simp
theorem pairNative_minus : pairNative (chirMinus N)=minusProjection (nativePlus N.val) := by
  rw [chirMinus_eq_compl,pairNative_sub,pairNative_one,pairNative_plus]
  rfl
end
end Step17Source.Occupied.NativePair
#print axioms Step17Source.Occupied.NativePair.chargePairPerm_even
#print axioms Step17Source.Occupied.NativePair.pairNative_J
#print axioms Step17Source.Occupied.NativePair.pairNative_plus
#print axioms Step17Source.Occupied.NativePair.pairNative_minus
