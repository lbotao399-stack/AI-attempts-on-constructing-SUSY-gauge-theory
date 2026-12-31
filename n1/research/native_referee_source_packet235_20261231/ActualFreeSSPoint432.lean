import ActualFreeSSGeometry432
import ActualSixChiralWickLite432

/-! Literal four-word point receiver. The chiral pairing table
is not a separate model: the two curvature legs are removed
first under the actual normal-Wick recursion, and the six
remaining odd factors have occurrence indices 0,...,5. -/
namespace ChargeCalibration
open GoT LatticeGap LatticeDag.FieldNodes LinearJets.RadialGaussian
open XuGap.ActualFiniteSU2OverlapU01 ActualSixChiralWickLite432
open scoped BigOperators Matrix
noncomputable section

def nestedPositions (x:Fin 4→R4) : Fin 6→R4 :=
  ![x 0,x 1,x 2,x 2,x 3,x 3]

def nestedSpin (a b:Fin 2) : Fin 6→Fin 4 :=
  ![![0,1] a,![2,3] b,0,1,2,3]

def nestedK (x:Fin 4→R4) (a b:Fin 2) : K6 :=
  fun i j=>spinorKernel (nestedSpin a b i) (nestedSpin a b j)
    (nestedPositions x i-nestedPositions x j)

theorem nested_sameChirality_zero (x:R4) (a b:Fin 2) :
    spinorKernel (![0,1] a) (![0,1] b) x=0 ∧
    spinorKernel (![2,3] a) (![2,3] b) x=0 := by
  fin_cases a <;> fin_cases b <;>
    simp [spinorKernel,gammaSpin,oldCinv,Fin.sum_univ_four]

theorem nested_chiral_coeff_zero (ν:Fin 4) (p:LowPlane) (a:Fin 2) :
    currentSCoeff ν 3 p (![2,3] a)=0 ∧
    currentSCoeff ν 0 p (![0,1] a)=0 := by
  obtain ⟨⟨i,j⟩,hij⟩:=p
  fin_cases ν <;> fin_cases i <;> fin_cases j <;> fin_cases a <;>
    simp_all [currentSCoeff,gammaSpin,Matrix.mul_apply,Fin.sum_univ_four]

def nestedMonoid (p q:LowPlane) (a b:Fin 2) (c c' d e:Fin 3) :
    Fin 4→FreeMonoid Factor :=
  ![currentPairMonoid p (![0,1] a) c,currentPairMonoid q (![2,3] b) c',
    pairMonoid 0 1 d,pairMonoid 2 3 e]

/-- The first actual Wick recursion removes the unique even
curvature match; same-slot exclusions in the remaining six
odd letters are already guaranteed by their chiral mismatch.
No abstract q-derivation is needed. -/
theorem nested_monoid_color (x:Fin 4→R4) (p q:LowPlane) (a b:Fin 2)
    (c c' d e:Fin 3) :
    wickWord x (nestedMonoid p q a b c c' d e)=
      if c=c' then curvatureKernel p.1.1 p.1.2 q.1.1 q.1.2 (x 0-x 1)*
        wrec (nestedK x a b) c d e 6 [0,1,2,3,4,5] else 0 := by
  classical
  -- Exact eight-tag list; its first tag is even and only the
  -- third can match it. All same-chiral remaining covariances
  -- vanish by literal gamma/C, including within B1 and B2.
  by_cases hcc:c=c'
  · subst c'
    fin_cases a <;> fin_cases b <;>
      simp [wickWord,nestedMonoid,currentPairMonoid,pairMonoid,wickRec,pairKernel,
        pairSign,isOdd,partials,nestedK,nestedSpin,nestedPositions,wrec,plusLabel,
        colorLabel,Fin.sum_univ_succ,nested_sameChirality_zero] <;> ring
  · simp [wickWord,nestedMonoid,currentPairMonoid,pairMonoid,wickRec,pairKernel,
      pairSign,isOdd,partials,Fin.sum_univ_succ,hcc]

/-- Fixed literal current spins and actual four-position moment.
This is the exact polynomial used for nested physical flux. -/
def nestedPointSum (x:Fin 4→R4) (ν μ:Fin 4) : ℂ :=
  ∑ p:LowPlane,∑ q:LowPlane,∑ a:Fin 2,∑ b:Fin 2,
    currentSCoeff ν 3 p (![0,1] a)*currentSCoeff μ 0 q (![2,3] b)*
      curvatureKernel p.1.1 p.1.2 q.1.1 q.1.2 (x 0-x 1)*
      (9*noLocal (nestedK x a b)+3*singleLocal (nestedK x a b))

/-- Separate finite expansion of the actual raw multilinear
map in all four slots. It is a finite polynomial identity;
no coincident insertions or distribution extension occur. -/
theorem nested_point_raw_read (x:Fin 4→R4) (ν μ:Fin 4) :
    rawMoment x (![rawS ν 3,rawS μ 0,rawB 0 1,rawB 2 3])=nestedPointSum x ν μ := by
  classical
  let I : Fin 4→Type := ![TPairIndex,TPairIndex,Fin 3,Fin 3]
  letI instI (i : Fin 4) : Fintype (I i) := by
    fin_cases i <;> dsimp [I] <;> infer_instance
  let F (i:Fin 4) : I i→Raw := by
    fin_cases i
    · exact SPairLetter ν 3
    · exact SPairLetter μ 0
    · exact fun c=>LinearJets.RadialGaussian.basisRaw (pairMonoid 0 1 c)
    · exact fun e=>LinearJets.RadialGaussian.basisRaw (pairMonoid 2 3 e)
  have hF : (fun i=>∑ t:I i,F i t)=
      (![rawS ν 3,rawS μ 0,rawB 0 1,rawB 2 3]:Fin 4→Raw) := by
    funext i
    fin_cases i
    · exact (rawS_finite_basis _ _).symm
    · exact (rawS_finite_basis _ _).symm
    · exact (rawB_basis_sum _ _).symm
    · exact (rawB_basis_sum _ _).symm
  rw [rawMoment_eq_universal,←hF,(rawMomentML x).map_sum F]
  -- The dependent tuple sum may be rearranged by the literal
  -- Fin4 product equivalence to TPairIndex² × Fin3²; no
  -- exchange of a limit is involved.
  let E : ((i:Fin 4)→I i) ≃ (TPairIndex×TPairIndex×Fin 3×Fin 3) :=
    { toFun:=fun t=>(t 0,t 1,t 2,t 3)
      invFun:=fun t=>by
        intro i
        fin_cases i
        · exact t.1
        · exact t.2.1
        · exact t.2.2.1
        · exact t.2.2.2
      left_inv:=by intro t; funext i; fin_cases i <;> rfl
      right_inv:=by intro t; rfl }
  rw [←E.symm.sum_comp]
  simp only [Fintype.sum_prod_type]
  -- Pull the two scalar coefficients from the raw monoid
  -- insertions. Keep the full 4-spin sum until the literal
  -- chirality zero identities are applied.
  simp_rw [show ∀ (p q:TPairIndex) (d e:Fin 3),
    (rawMomentML x) (fun i=>F i (E.symm (p,q,d,e) i)) =
      currentSCoeff ν 3 p.1 p.2.1*currentSCoeff μ 0 q.1 q.2.1*
      wickWord x (![currentPairMonoid p.1 p.2.1 p.2.2,
        currentPairMonoid q.1 q.2.1 q.2.2,pairMonoid 0 1 d,pairMonoid 2 3 e]) from by
      intro p q d e
      have he : (fun i=>F i (E.symm (p,q,d,e) i)) =
        (fun i=> (![currentSCoeff ν 3 p.1 p.2.1,currentSCoeff μ 0 q.1 q.2.1,1,1]:Fin 4→ℂ) i •
          LinearJets.RadialGaussian.basisRaw
            ((![currentPairMonoid p.1 p.2.1 p.2.2,
              currentPairMonoid q.1 q.2.1 q.2.2,pairMonoid 0 1 d,pairMonoid 2 3 e]) i)) := by
        funext i
        fin_cases i <;> simp [F,E,SPairLetter]
      rw [he,MultilinearMap.map_smul_univ,rawMoment_basis,Fin.prod_univ_four]
      simp]
  simp only [Fintype.sum_prod_type]
  -- Split each full four-spin sum into upper/lower blocks,
  -- discarding the irrelevant half by the literal S coefficients.
  simp_rw [Fin.sum_univ_four]
  simp only [nested_chiral_coeff_zero,zero_mul,mul_zero,zero_add,add_zero]
  -- Remaining colors and two active chiral values are exactly
  -- nestedMonoid's six-odd-leg recursion.
  simp_rw [←nestedMonoid,nested_monoid_color]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
  simp_rw [six_chiral_color]
  unfold nestedPointSum
  simp [Fin.sum_univ_two,Finset.sum_mul,Finset.mul_sum,Finset.sum_comm]
  ring

theorem nestedSS_point_read (ν μ:Fin 4) (zw xy:Fin 2→E4) :
    nestedSSpoint ν μ zw xy=
      nestedPointSum (![oldCoords (zw 0),oldCoords (zw 1),
        oldCoords (xy 0),oldCoords (xy 1)]) ν μ := by
  unfold nestedSSpoint pointRaw
  have h (i:Fin 4) : LinearJets.RadialRaw.expand
      (![rawS ν 3,rawS μ 0,rawB 0 1,rawB 2 3] i)=
      ![rawS ν 3,rawS μ 0,rawB 0 1,rawB 2 3] i := by
    fin_cases i <;> simp [radial_expand_rawS,radial_expand_rawB]
  simp_rw [h]
  exact nested_point_raw_read _ ν μ

end
end ChargeCalibration

#print axioms ChargeCalibration.nested_monoid_color
#print axioms ChargeCalibration.nestedSS_point_read
