import ActualLinkedHeatSpectrum

/-! Full paired eigenbasis of the actual admitted linked H, assembled
from actual eigenspaces. The basis index and pair count are derived;
not an independently postulated spectral list. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Step18Aux.Heat
open Matrix Complex
open scoped Matrix.Norms.L2Operator InnerProductSpace BigOperators
open Step17Source.Occupied.Native Step17Source.Occupied.Reindex
open XuGap.ActualU2QuaternionicBasis
open XuGap.ActualFiniteSU2OverlapU01 (Op Slot wilsonH)
variable {N : ℕ+} {U : Paper.GaugeField (N*2)}
variable (h : Paper.Regular (Paper.fermionLinks U))

def valueSet : Finset ℝ :=
  Finset.univ.image (linked_h_hermitian N U h).eigenvalues

abbrev Value := ↥(valueSet h)

def groupPair (r : Value h) : List (Euc N×Euc N) :=
  Classical.choose (actual_eigenpair_basis N U r.val)

theorem groupPair_good (r : Value h) :
    GoodPairs (antiunitary N) (linkedEig N U r.val) (groupPair h r) :=
  Classical.choose_spec (actual_eigenpair_basis N U r.val)

abbrev ActualPair := Σ r : Value h, Fin (groupPair h r).length

def actualLam (j : ActualPair h) : ℝ := j.1.val

def pairAt (j : ActualPair h) : Euc N×Euc N := (groupPair h j.1).get j.2

def pairVec (j : ActualPair h×Fin 2) : Euc N :=
  if j.2=0 then (pairAt h j.1).1 else (pairAt h j.1).2

theorem pairAt_mem (j : ActualPair h) : pairAt h j∈groupPair h j.1 :=
  List.get_mem _ _

theorem pairVec_eig (j : ActualPair h×Fin 2) :
    pairVec h j∈linkedEig N U (actualLam h j.1) := by
  have hp := (groupPair_good h j.1.1).1 (pairAt h j.1) (pairAt_mem h j.1)
  by_cases hj:j.2=0 <;> simp [pairVec,hj,actualLam,hp.1,hp.2.1]

theorem pairVec_partner (j : ActualPair h) :
    pairVec h (j,1)= -antiunitary N (pairVec h (j,0)) := by
  have hp := (groupPair_good h j.1).1 (pairAt h j) (pairAt_mem h j)
  simpa [pairVec] using hp.2.2.1

theorem pairVec_diag (j : ActualPair h×Fin 2) :
    ⟪pairVec h j,pairVec h j⟫_ℂ=1 := by
  have hp := (groupPair_good h j.1.1).1 (pairAt h j.1) (pairAt_mem h j.1)
  by_cases hj:j.2=0
  · simp only [pairVec,hj,if_true]
    exact hp.2.2.2.1
  · simp only [pairVec,hj,if_false]
    exact hp.2.2.2.2.1

theorem pairVec_samepair_inner (j : ActualPair h) :
    ⟪pairVec h (j,0),pairVec h (j,1)⟫_ℂ=0 := by
  have hp := (groupPair_good h j.1).1 (pairAt h j) (pairAt_mem h j)
  simpa [pairVec] using hp.2.2.2.2.2

theorem pairVec_distinctpair_sameval (r : Value h)
    (i j : Fin (groupPair h r).length) (hi : i<j) (a b : Fin 2) :
    ⟪pairVec h (⟨r,i⟩,a),pairVec h (⟨r,j⟩,b)⟫_ℂ=0 := by
  have hh := List.pairwise_iff_get.mp (groupPair_good h r).2.1 i j hi
  fin_cases a <;> fin_cases b
  · exact hh.1
  · exact hh.2.1
  · exact hh.2.2.1
  · exact hh.2.2.2

theorem pairVec_distinctval (i j : ActualPair h×Fin 2)
    (hh : i.1.1≠j.1.1) : ⟪pairVec h i,pairVec h j⟫_ℂ=0 := by
  let H := Matrix.toEuclideanLin (Hlinked N U)
  have hs : H.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr (linked_h_hermitian N U h)
  have hx := pairVec_eig h i
  have hy := pairVec_eig h j
  have hn : (actualLam h i.1 : ℂ) ≠ (actualLam h j.1 : ℂ) := by
    intro he
    apply hh
    apply Subtype.ext
    exact Complex.ofReal_injective he
  exact hs.orthogonalFamily_eigenspaces.pairwise hn.symm hy (pairVec h i) hx

theorem pairVec_orthonormal : Orthonormal ℂ (pairVec h) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  by_cases he:i=j
  · subst j
    rw [if_pos rfl]
    exact pairVec_diag h i
  · rw [if_neg he]
    rcases i with ⟨⟨r,i⟩,a⟩
    rcases j with ⟨⟨s,j⟩,b⟩
    by_cases hrs:r=s
    · subst s
      rcases lt_trichotomy i j with hij|hij|hji
      · exact pairVec_distinctpair_sameval h r i j hij a b
      · subst j
        have hab : a≠b := by intro hab; subst b; exact he rfl
        fin_cases a <;> fin_cases b
        · exact (hab rfl).elim
        · exact pairVec_samepair_inner h _
        · change ⟪pairVec h (⟨r,i⟩,1),pairVec h (⟨r,i⟩,0)⟫_ℂ=0
          rw [←inner_conj_symm,pairVec_samepair_inner,map_zero]
        · exact (hab rfl).elim
      · rw [←inner_conj_symm,pairVec_distinctpair_sameval h r j i hji b a,map_zero]
    · exact pairVec_distinctval h _ _ hrs

theorem pairVec_span :
    Submodule.span ℂ (Set.range (pairVec h))=⊤ := by
  classical
  let b := (linked_h_hermitian N U h).eigenvectorBasis
  apply top_unique
  rw [←b.toBasis.span_eq]
  apply Submodule.span_le.mpr
  rintro x ⟨i,rfl⟩
  let r : Value h := ⟨(linked_h_hermitian N U h).eigenvalues i,
    Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  have hx : b i∈linkedEig N U r.val := by
    apply Module.End.mem_eigenspace_iff.mpr
    ext j
    exact congrArg (fun z:Slot N.val→ℂ=>z j)
      ((linked_h_hermitian N U h).mulVec_eigenvectorBasis i)
  rw [←(groupPair_good h r).2.2] at hx
  have hs : Submodule.span ℂ {u:Euc N|u∈pairFlat (groupPair h r)} ≤
      Submodule.span ℂ (Set.range (pairVec h)) := by
    apply Submodule.span_le.mpr
    intro v hv
    change v∈List.flatMap (fun p=>[p.1,p.2]) (groupPair h r) at hv
    obtain ⟨z,hz,hv⟩ := List.mem_flatMap.mp hv
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hz
    rcases List.mem_cons.mp hv with hv|hv
    · apply Submodule.subset_span
      refine ⟨(⟨r,i⟩,0),?_⟩
      change ((groupPair h r).get i).1=v
      rw [hi]
      exact hv.symm
    · obtain hv := List.mem_singleton.mp hv
      apply Submodule.subset_span
      refine ⟨(⟨r,i⟩,1),?_⟩
      change ((groupPair h r).get i).2=v
      rw [hi]
      exact hv.symm
  exact hs hx

def actualPairBasis : OrthonormalBasis (ActualPair h×Fin 2) ℂ (Euc N) :=
  OrthonormalBasis.mk (pairVec_orthonormal h) (pairVec_span h).ge

theorem actualPairBasis_apply (i : ActualPair h×Fin 2) :
    actualPairBasis h i=pairVec h i := by
  rw [actualPairBasis,OrthonormalBasis.coe_mk]

theorem actualPairBasis_card : Fintype.card (ActualPair h)*2=Fintype.card (Slot N.val) := by
  -- replace cardinal rank via finite dimension
  have hh := Module.finrank_eq_card_basis (actualPairBasis h).toBasis
  rw [Fintype.card_prod,Fintype.card_fin] at hh
  simpa using hh.symm

theorem actual_lam_gap (j : ActualPair h) : (1/2:ℝ)≤|actualLam h j| :=
  actual_eigen_gap N U h _ _ (pairVec_eig h (j,0)) (pairVec_diag h (j,0))

#print axioms actual_eigenpair_basis
#print axioms pairVec_orthonormal
#print axioms pairVec_span
#print axioms actualPairBasis
#print axioms actualPairBasis_card
#print axioms actual_lam_gap
end Step18Aux.Heat
