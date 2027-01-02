import B7ActualOldRHSXiCenterCube432
import ActualOriginalRHSNormalizedWindowReadJan02
import Mathlib.Tactic

/-! Exact native centered torus distance and finite-color greedy
center/width locality. The master list is all possible original
record numbers; absent color steps are identities. No arbitrary
global local geometry premise. Native replay pending. -/
namespace Step17Source.Occupied.OriginalRHSCenterLocalityJan02
open Step17Source.Occupied.Marked XuGap.ActualNativeFaceSelectorBall851
noncomputable section
variable {n:ℕ}[NeZero n]

theorem supDist_triangle (x y z:Site n):
    nativeSupDist x z≤nativeSupDist x y+nativeSupDist y z := by
  obtain ⟨a,ha,hA⟩:=nativeSupSpec x y
  obtain ⟨b,hb,hB⟩:=nativeSupSpec y z
  unfold nativeSupDist
  apply Nat.find_min' (existsRadius x z)
  refine ⟨a+b,?_,?_⟩
  · rw [←hb,←ha]
    funext i
    simp [torusShift,Pi.add_apply,Int.cast_add,add_assoc]
  · intro i
    change |a i+b i|≤_
    exact (abs_add_le _ _).trans (by exact_mod_cast add_le_add (hA i) (hB i))

def colorAgree (χ χ':Site n→ℕ)(x:Site n)(R:ℕ):Prop :=
  ∀y,nativeSupDist x y≤R→χ y=χ' y

theorem supDist_self (x:Site n):nativeSupDist x x=0 := by
  apply Nat.eq_zero_of_le_zero
  unfold nativeSupDist
  apply Nat.find_min' (existsRadius x x)
  exact ⟨0,by funext i;simp [torusShift],by intro i;simp⟩

theorem restrictColorAgree (χ χ':Site n→ℕ)(x y:Site n)(a b:ℕ)
    (hc:colorAgree χ χ' x (a+b))(hxy:nativeSupDist x y≤a):
    colorAgree χ χ' y b :=
  fun z hz=>hc z ((supDist_triangle x y z).trans (add_le_add hxy hz))

variable (χ χ':Site n→ℕ)(C0 H:ℕ)

/-- One actual center color step consults all earlier accepted sites
only within H; all negatives in that ball are retained. -/
theorem centerStepLocal (A B:Finset (Site n))(c:ℕ)(x:Site n)
    (hχ:χ x=χ' x)(hA:∀y,nativeSupDist x y≤H→(y∈A↔y∈B)):
    x∈actualOldRHSAcceptColor432 χ H A c↔
      x∈actualOldRHSAcceptColor432 χ' H B c := by
  classical
  have hx:=hA x (by simp [supDist_self])
  have hneg:(∀y∈A,H<nativeSupDist x y)↔(∀y∈B,H<nativeSupDist x y):=by
    constructor
    · intro h y hy
      by_contra! hy'
      exact (not_lt_of_ge hy') (h y ((hA y hy').mpr hy))
    · intro h y hy
      by_contra! hy'
      exact (not_lt_of_ge hy') (h y ((hA y hy').mp hy))
  simp [actualOldRHSAcceptColor432,hx,hχ,hneg]

/-- Fold exactly the same finite fixed master color list. The
initializations are identical ∅, so only length * H of original
site-color queries are needed. Absent colors still take no step. -/
theorem centerFoldLocal (cs:List ℕ)(x:Site n)
    (h:colorAgree χ χ' x (cs.length*H)):
    x∈cs.foldl (actualOldRHSAcceptColor432 χ H) ∅↔
      x∈cs.foldl (actualOldRHSAcceptColor432 χ' H) ∅ := by
  induction cs using List.reverseRecOn generalizing x with
  | nil=>rfl
  | append_singleton cs c ih=>
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil]
    apply centerStepLocal χ χ' H _ _ c x
    · exact h x (by simp [supDist_self])
    · intro y hy
      apply ih y
      intro z hz
      apply h z
      have ht: nativeSupDist x z ≤ H+cs.length*H :=
        (supDist_triangle x y z).trans (add_le_add hy hz)
      simpa [Nat.add_mul,add_comm] using ht

/-- A color absent from the literal physical site color field is
an identity step, so extending both private sorted color rosters
to the fixed sorted all-possible-record list has no effect. -/
theorem absentCenterStep (A:Finset (Site n))(c:ℕ)(hc:∀x,χ x≠c):
    actualOldRHSAcceptColor432 χ H A c=A := by
  classical
  ext x
  simp [actualOldRHSAcceptColor432,hc x]

theorem absentWidthStep (A:Finset (Site n))(w:Site n→ℕ)(c:ℕ)(hc:∀x,χ x≠c):
    actualOldRHSAssignColorWidths432 χ C0 H A w c=w := by
  funext x
  simp [actualOldRHSAssignColorWidths432,hc x]

section MasterColorRoster
variable (allColors:Finset ℕ)
variable (hMaster:∀x:Site n,χ x∈allColors)

theorem masterRoster_filter_present:
    actualOldRHSColorRoster432 χ=
      (allColors.sort (·≤·)).filter (fun c=>decide (∃x:Site n,χ x=c)) := by
  classical
  let l:List ℕ:=(allColors.sort (·≤·)).filter (fun c=>decide (∃x:Site n,χ x=c))
  have hn:l.Nodup:=(Finset.sort_nodup allColors (·≤·)).filter _
  have hp:l.Pairwise (·≤·):=(Finset.pairwise_sort allColors (·≤·)).filter _
  have hf:l.toFinset=(Finset.univ.image χ):=by
    ext c
    simp only [l,List.mem_toFinset,List.mem_filter,Finset.mem_sort,decide_eq_true_eq,Finset.mem_image,
      Finset.mem_univ,true_and]
    constructor
    · exact fun h=>h.2
    · rintro ⟨x,hx⟩
      exact ⟨hx ▸ hMaster x,⟨x,hx⟩⟩
  have hs: l.toFinset.sort (·≤·)=l:=(List.toFinset_sort (r:=fun i j:ℕ=>i≤j) hn).mpr hp
  simpa [actualOldRHSColorRoster432,hf,l] using hs

/-- Identity steps from absent colors may be inserted anywhere in
the true sorted order, preserving the actual fold value. -/
theorem foldl_insert_absent {A:Type}(f:A→ℕ→A)
    (hAbsent:∀a c,(∀x:Site n,χ x≠c)→f a c=a)(cs:List ℕ)(init:A):
    (cs.filter (fun c=>decide (∃x:Site n,χ x=c))).foldl f init=cs.foldl f init := by
  classical
  induction cs generalizing init with
  | nil=>rfl
  | cons c cs ih=>
    by_cases hc:∃x:Site n,χ x=c
    · simpa [List.filter_cons,hc,List.foldl_cons] using ih (f init c)
    · simp only [List.filter_cons,decide_eq_false hc,if_false,List.foldl_cons]
      rw [hAbsent init c (fun x h=>hc ⟨x,h⟩)]
      exact ih init

theorem actualCenters_master :
    actualOldRHSCenters432 χ H=
      (allColors.sort (·≤·)).foldl (actualOldRHSAcceptColor432 χ H) ∅ := by
  unfold actualOldRHSCenters432
  rw [masterRoster_filter_present χ allColors hMaster]
  exact foldl_insert_absent χ (actualOldRHSAcceptColor432 χ H)
    (fun A c h=>absentCenterStep χ H A c h) _ _

theorem actualWidths_master :
    actualOldRHSCenterWidths432 χ C0 H=
      (allColors.sort (·≤·)).foldl
        (actualOldRHSAssignColorWidths432 χ C0 H
          ((allColors.sort (·≤·)).foldl (actualOldRHSAcceptColor432 χ H) ∅))
        (fun _=>0) := by
  unfold actualOldRHSCenterWidths432
  rw [masterRoster_filter_present χ allColors hMaster,actualCenters_master χ H allColors hMaster]
  exact foldl_insert_absent χ
    (actualOldRHSAssignColorWidths432 χ C0 H
      ((allColors.sort (·≤·)).foldl (actualOldRHSAcceptColor432 χ H) ∅))
    (fun A c h=>absentWidthStep χ C0 H _ A c h) _ _

end MasterColorRoster

/-- Exact chosen half-width index depends only on the actual
accepted-site indicator and widths/colors in the radius 1000H
ball, even when a candidate is rejected or the off-source
default is used. No new selector is introduced. -/
theorem widthIndexLocal (A B:Finset (Site n))(w w':Site n→ℕ)(x:Site n)
    (hχ:colorAgree χ χ' x (1000*H))
    (hA:∀y,nativeSupDist x y≤1000*H→(y∈A↔y∈B))
    (hw:∀y,nativeSupDist x y≤1000*H→w y=w' y):
    actualOldRHSWidthIndex432 χ C0 H A w x=
      actualOldRHSWidthIndex432 χ' C0 H B w' x := by
  classical
  have hcx:=hχ x (by simp [supDist_self])
  have hAllowed:∀j,actualOldRHSWidthAllowed432 χ C0 H A w x j↔
    actualOldRHSWidthAllowed432 χ' C0 H B w' x j:=by
    intro j
    constructor
    · intro h y hy hlt hd
      rw [←hw y hd]
      apply h y ((hA y hd).mpr hy)
      · rw [hχ y hd,hcx]; exact hlt
      · exact hd
    · intro h y hy hlt hd
      rw [hw y hd]
      apply h y ((hA y hd).mp hy)
      · rw [←hχ y hd,←hcx]; exact hlt
      · exact hd
  unfold actualOldRHSWidthIndex432
  have hSet:(Finset.range (16*actualOldRHSMaxEarlierCenters432+1)).filter
      (actualOldRHSWidthAllowed432 χ C0 H A w x)=
      (Finset.range (16*actualOldRHSMaxEarlierCenters432+1)).filter
      (actualOldRHSWidthAllowed432 χ' C0 H B w' x):=by
    ext j
    simp [hAllowed j]
  rw [hSet]

theorem widthStepLocal (A B:Finset (Site n))(w w':Site n→ℕ)(c:ℕ)(x:Site n)
    (hχ:colorAgree χ χ' x (1000*H))
    (hA:∀y,nativeSupDist x y≤1000*H→(y∈A↔y∈B))
    (hw:∀y,nativeSupDist x y≤1000*H→w y=w' y):
    actualOldRHSAssignColorWidths432 χ C0 H A w c x=
      actualOldRHSAssignColorWidths432 χ' C0 H B w' c x := by
  have hx:=supDist_self x
  have hChoice:(x∈A∧χ x=c)↔(x∈B∧χ' x=c):=by
    rw [hA x (by simp [hx]),hχ x (by simp [hx])]
  unfold actualOldRHSAssignColorWidths432
  by_cases h:x∈A∧χ x=c
  · rw [if_pos h,if_pos (hChoice.mp h),widthIndexLocal χ χ' C0 H A B w w' x hχ hA hw]
  · rw [if_neg h,if_neg (fun hp=>h (hChoice.mpr hp))]
    exact hw x (by simp [hx])

/-- Both final accepted sets are formed on the same fixed master
color list. The previous widths at a queried site after k steps
require KH+1000*k*H of original color data. -/
theorem widthFoldLocal (master cs:List ℕ)(x:Site n)
    (h:colorAgree χ χ' x (master.length*H+cs.length*(1000*H))):
    cs.foldl (actualOldRHSAssignColorWidths432 χ C0 H
      (master.foldl (actualOldRHSAcceptColor432 χ H) ∅)) (fun _=>0) x=
    cs.foldl (actualOldRHSAssignColorWidths432 χ' C0 H
      (master.foldl (actualOldRHSAcceptColor432 χ' H) ∅)) (fun _=>0) x := by
  induction cs using List.reverseRecOn generalizing x with
  | nil=>rfl
  | append_singleton cs c ih=>
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil]
    apply widthStepLocal χ χ' C0 H
    · intro y hy
      apply h y
      simp only [List.length_append,List.length_singleton,Nat.add_mul,Nat.one_mul]
      omega
    · intro y hy
      apply centerFoldLocal χ χ' H master y
      intro z hz
      apply h z
      have ht: nativeSupDist x z≤1000*H+master.length*H :=
        (supDist_triangle x y z).trans (add_le_add hy hz)
      simp only [List.length_append,List.length_singleton,Nat.add_mul,Nat.one_mul]
      omega
    · intro y hy
      apply ih y
      intro z hz
      apply h z
      have ht: nativeSupDist x z≤1000*H+(master.length*H+cs.length*(1000*H)) :=
        (supDist_triangle x y z).trans (add_le_add hy hz)
      simpa [Nat.add_mul,add_comm,add_left_comm,add_assoc] using ht

theorem actualCentersLocal (allColors:Finset ℕ)
    (hMaster:∀x:Site n,χ x∈allColors)(hMaster':∀x:Site n,χ' x∈allColors)
    (x:Site n)(h:colorAgree χ χ' x (allColors.card*H)):
    x∈actualOldRHSCenters432 χ H↔x∈actualOldRHSCenters432 χ' H := by
  rw [actualCenters_master χ H allColors hMaster,actualCenters_master χ' H allColors hMaster']
  exact centerFoldLocal χ χ' H _ x (by simpa using h)

theorem actualWidthsLocal (allColors:Finset ℕ)
    (hMaster:∀x:Site n,χ x∈allColors)(hMaster':∀x:Site n,χ' x∈allColors)
    (x:Site n)(h:colorAgree χ χ' x (allColors.card*H+allColors.card*(1000*H))):
    actualOldRHSCenterWidths432 χ C0 H x=actualOldRHSCenterWidths432 χ' C0 H x := by
  rw [actualWidths_master χ C0 H allColors hMaster,
      actualWidths_master χ' C0 H allColors hMaster']
  exact widthFoldLocal χ χ' C0 H _ _ x (by simpa using h)


end
end Step17Source.Occupied.OriginalRHSCenterLocalityJan02
