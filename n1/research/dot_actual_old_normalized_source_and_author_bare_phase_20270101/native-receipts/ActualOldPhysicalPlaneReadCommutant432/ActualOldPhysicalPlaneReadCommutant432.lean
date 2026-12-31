import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic

/-! The literal six increasing physical plane slots in the old
Insertions(3) current reading, after the fixed Clifford-bivector
twist on each separately preserved odd charge. No finite rotation
average of a numerical transfer is substituted for actual symmetry.
The actual signed reading covariance and Weyl commutant reduction
supply h to the terminal. Source-only. -/
noncomputable section
namespace XuGap

open scoped BigOperators Matrix

abbrev ActualOldReadPlane432 := {p:Fin 4×Fin 4 // p.1<p.2}

def actualOldReadPlaneSet432 (p:ActualOldReadPlane432):Finset (Fin 4):=
  {p.val.1,p.val.2}

def actualOldReadPlaneMap432 (σ:Equiv.Perm (Fin 4))
    (p:ActualOldReadPlane432):ActualOldReadPlane432:=
  ⟨(min (σ p.val.1) (σ p.val.2),max (σ p.val.1) (σ p.val.2)),by
    exact min_lt_max.mpr (fun h=>p.property.ne (σ.injective h))⟩

def actualOldReadPlaneClass432 (p q:ActualOldReadPlane432):ℕ:=
  (actualOldReadPlaneSet432 p∩actualOldReadPlaneSet432 q).card

/-- Each pair of actual increasing physical planes with the same
intersection cardinality has one true common axis permutation.
The domain is exactly six increasing planes, no multiplicity. -/
theorem actualOldReadPlaneOrbit432
    (p q r s:ActualOldReadPlane432)
    (h:actualOldReadPlaneClass432 p q=actualOldReadPlaneClass432 r s):
    ∃σ:Equiv.Perm (Fin 4),actualOldReadPlaneMap432 σ p=r ∧
      actualOldReadPlaneMap432 σ q=s:=by
  revert p q r s
  decide

def actualOldReadPlaneI432:Matrix ActualOldReadPlane432 ActualOldReadPlane432 ℂ:=1

def actualOldReadPlaneJ432:Matrix ActualOldReadPlane432 ActualOldReadPlane432 ℂ:=
  fun _ _=>1

def actualOldReadPlaneB432:Matrix ActualOldReadPlane432 ActualOldReadPlane432 ℂ:=
  fun p q=>if actualOldReadPlaneClass432 p q=0 then 1 else 0

theorem actualOldReadPlaneClassEq432 (p q:ActualOldReadPlane432):
    actualOldReadPlaneClass432 p q=2↔p=q:=by
  revert p q
  decide

theorem actualOldReadPlaneClassLe432 (p q:ActualOldReadPlane432):
    actualOldReadPlaneClass432 p q≤2:=by
  revert p q
  decide

theorem actualOldReadPlaneComplementCount432 (p:ActualOldReadPlane432):
    ∃!q:ActualOldReadPlane432,actualOldReadPlaneClass432 p q=0:=by
  change ∃q:ActualOldReadPlane432,actualOldReadPlaneClass432 p q=0 ∧
    ∀k:ActualOldReadPlane432,actualOldReadPlaneClass432 p k=0→k=q
  revert p
  decide

theorem actualOldReadPlaneClassSymm432 (p q:ActualOldReadPlane432):
    actualOldReadPlaneClass432 p q=actualOldReadPlaneClass432 q p:=by
  unfold actualOldReadPlaneClass432
  rw [Finset.inter_comm]

theorem actualOldReadPlaneBRow432 (p:ActualOldReadPlane432):
    ∑q:ActualOldReadPlane432,actualOldReadPlaneB432 p q=1:=by
  obtain ⟨q,hq,hu⟩:=actualOldReadPlaneComplementCount432 p
  unfold actualOldReadPlaneB432
  rw [Finset.sum_eq_single q]
  · simp [hq]
  · intro k _ hk
    have he:actualOldReadPlaneClass432 p k≠0:=fun h=>hk (hu k h)
    simp [he]
  · simp

theorem actualOldReadPlaneBCol432 (q:ActualOldReadPlane432):
    ∑p:ActualOldReadPlane432,actualOldReadPlaneB432 p q=1:=by
  simpa only [actualOldReadPlaneB432,actualOldReadPlaneClassSymm432] using
    actualOldReadPlaneBRow432 q

theorem actualOldReadPlaneJB432:
    actualOldReadPlaneJ432*actualOldReadPlaneB432=actualOldReadPlaneJ432:=by
  ext p q
  simp [Matrix.mul_apply,actualOldReadPlaneJ432,actualOldReadPlaneBCol432]

theorem actualOldReadPlaneBJ432:
    actualOldReadPlaneB432*actualOldReadPlaneJ432=actualOldReadPlaneJ432:=by
  ext p q
  simp [Matrix.mul_apply,actualOldReadPlaneJ432,actualOldReadPlaneBRow432]

/-- The actual physical orbit matrix is in span of I,J,B, not a
freely fitted symmetric matrix. Representatives are literal
increasing planes 01,02,23. -/
theorem actualOldReadPlaneOrbitDecompose432
    (M:Matrix ActualOldReadPlane432 ActualOldReadPlane432 ℂ)
    (h:∀σ p q,M (actualOldReadPlaneMap432 σ p)
      (actualOldReadPlaneMap432 σ q)=M p q):
    ∃a b c:ℂ,M=a • actualOldReadPlaneI432+
      b • actualOldReadPlaneJ432+c • actualOldReadPlaneB432:=by
  let p:ActualOldReadPlane432:=⟨(0,1),by decide⟩
  let q:ActualOldReadPlane432:=⟨(0,2),by decide⟩
  let r:ActualOldReadPlane432:=⟨(2,3),by decide⟩
  let m2:=M p p
  let m1:=M p q
  let m0:=M p r
  refine ⟨m2-m1,m1,m0-m1,?_⟩
  ext i j
  have hle:=actualOldReadPlaneClassLe432 i j
  by_cases h2:actualOldReadPlaneClass432 i j=2
  · obtain ⟨σ,hi,hj⟩:=actualOldReadPlaneOrbit432 p p i j
      (by change 2=actualOldReadPlaneClass432 i j;exact h2.symm)
    have hm:=h σ p p
    have he:i=j:=(actualOldReadPlaneClassEq432 i j).mp h2
    rw [hi] at hm
    rw [←he]
    have h2' : actualOldReadPlaneClass432 i i=2:=(actualOldReadPlaneClassEq432 i i).mpr rfl
    simp [actualOldReadPlaneI432,actualOldReadPlaneJ432,actualOldReadPlaneB432,
      Matrix.smul_apply,Matrix.one_apply,h2',hm,m2,m1] <;> ring
  · have hne:i≠j:=fun h=>h2 ((actualOldReadPlaneClassEq432 i j).mpr h)
    by_cases h0:actualOldReadPlaneClass432 i j=0
    · obtain ⟨σ,hi,hj⟩:=actualOldReadPlaneOrbit432 p r i j
        (by change 0=actualOldReadPlaneClass432 i j;exact h0.symm)
      have hm:=h σ p r
      rw [hi,hj] at hm
      simp [actualOldReadPlaneI432,actualOldReadPlaneJ432,actualOldReadPlaneB432,
        Matrix.smul_apply,hne,h0,hm,m0,m1] <;> ring
    · have h1:actualOldReadPlaneClass432 i j=1:=by omega
      obtain ⟨σ,hi,hj⟩:=actualOldReadPlaneOrbit432 p q i j
        (by change 1=actualOldReadPlaneClass432 i j;exact h1.symm)
      have hm:=h σ p q
      rw [hi,hj] at hm
      simp [actualOldReadPlaneI432,actualOldReadPlaneJ432,actualOldReadPlaneB432,
        Matrix.smul_apply,hne,h0,hm,m1]

theorem actualOldReadPlaneOrbitCommute432
    (M N:Matrix ActualOldReadPlane432 ActualOldReadPlane432 ℂ)
    (hM:∀σ p q,M (actualOldReadPlaneMap432 σ p)
      (actualOldReadPlaneMap432 σ q)=M p q)
    (hN:∀σ p q,N (actualOldReadPlaneMap432 σ p)
      (actualOldReadPlaneMap432 σ q)=N p q):M*N=N*M:=by
  obtain ⟨a,b,c,hm⟩:=actualOldReadPlaneOrbitDecompose432 M hM
  obtain ⟨d,e,f,hn⟩:=actualOldReadPlaneOrbitDecompose432 N hN
  rw [hm,hn]
  simp only [actualOldReadPlaneI432,Matrix.add_mul,Matrix.mul_add,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,
    actualOldReadPlaneJB432,actualOldReadPlaneBJ432]
  module

end XuGap
#print axioms XuGap.actualOldReadPlaneOrbit432
#print axioms XuGap.actualOldReadPlaneOrbitCommute432
