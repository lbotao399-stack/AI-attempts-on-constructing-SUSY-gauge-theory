import OriginalActualCountableColumnPath948
import Mathlib.Tactic

/-! Original actual curved compression endpoint path source: retain
the entire countable Neumann/binomial chain between genuine finite
left and right source path lists. Every endpoint and internal
occurrence remains distinct; summability and signed regrouping
are derived without taking absolute signed numerical residuals
as a path majorant. -/
namespace OriginalActualCompletePathMatrix948
open scoped BigOperators Matrix
noncomputable section
variable {l m n:Type}[Fintype l][Fintype m][Fintype n][DecidableEq m]

def sandwichPath (A:PathMatrix l m)(E:PathMatrix m m)(B:PathMatrix m n)(k:ℕ):
    PathMatrix l n:=mulPath A (mulPath (powPath E k) B)

omit [Fintype l] [Fintype n] in
theorem sandwichSigned (A:PathMatrix l m)(E:PathMatrix m m)(B:PathMatrix m n)(k:ℕ):
    signed (sandwichPath A E B k)=signed A*((signed E)^k*signed B):=by
  rw [sandwichPath,signed_mulPath,signed_mulPath,powPath_signed]

theorem sandwichBoth (A:PathMatrix l m)(E:PathMatrix m m)(B:PathMatrix m n)
    (a b q:ℝ)(ha:0≤a)(hb:0≤b)(hq:0≤q)
    (hA:PathBoth A a)(hB:PathBoth B b)(hE:PathBoth E q)(k:ℕ):
    PathBoth (sandwichPath A E B k) (a*b*q^k):=by
  unfold sandwichPath
  have hinner:=pathBoth_mul (powPath E k) B (q^k) b (pow_nonneg hq _) hb
    (powPathBoth E q hq hE k) hB
  have houter:=pathBoth_mul A _ a (q^k*b) ha (mul_nonneg (pow_nonneg hq _) hb) hA hinner
  convert houter using 1; ring

abbrev FamilyEntry (F:ℕ→PathMatrix l n)(i:l)(j:n):Type:=Σ k:ℕ,(F k).Path i j
abbrev FamilyRow (F:ℕ→PathMatrix l n)(i:l):Type:=Σ k:ℕ,Σ j:n,(F k).Path i j
abbrev FamilyCol (F:ℕ→PathMatrix l n)(j:n):Type:=Σ k:ℕ,Σ i:l,(F k).Path i j

def familyCoef (F:ℕ→PathMatrix l n)(c:ℕ→ℂ)(i:l)(j:n)(p:FamilyEntry F i j):ℂ:=
  c p.1*(F p.1).coef i j p.2

def familyEntryPrice (F:ℕ→PathMatrix l n)(c:ℕ→ℂ)(i:l)(j:n)(p:FamilyEntry F i j):ℝ:=
  ‖familyCoef F c i j p‖*(F p.1).weight i j p.2

def familyRowPrice (F:ℕ→PathMatrix l n)(c:ℕ→ℂ)(i:l)(p:FamilyRow F i):ℝ:=
  familyEntryPrice F c i p.2.1 ⟨p.1,p.2.2⟩

def familyColPrice (F:ℕ→PathMatrix l n)(c:ℕ→ℂ)(j:n)(p:FamilyCol F j):ℝ:=
  familyEntryPrice F c p.2.1 j ⟨p.1,p.2.2⟩

omit [Fintype l] [Fintype n] in
theorem familyEntryFactor (F:ℕ→PathMatrix l n)(c:ℕ→ℂ)(i:l)(j:n)(k:ℕ):
    (∑' p:(F k).Path i j,familyEntryPrice F c i j ⟨k,p⟩)=‖c k‖*absPrice (F k) i j:=by
  letI:=(F k).finite i j
  rw [tsum_fintype]
  simp only [familyEntryPrice,familyCoef,absPrice,norm_mul,Finset.mul_sum,mul_assoc]

omit [Fintype l] in
theorem familyRowFactor (F:ℕ→PathMatrix l n)(c:ℕ→ℂ)(i:l)(k:ℕ):
    (∑' p:Σ j:n,(F k).Path i j,familyRowPrice F c i ⟨k,p⟩)=‖c k‖*∑ j,absPrice (F k) i j:=by
  letI:∀ j,Fintype ((F k).Path i j):=fun j=>(F k).finite i j
  rw [tsum_fintype,Fintype.sum_sigma]
  simp only [familyRowPrice,familyEntryPrice,familyCoef,absPrice,norm_mul,Finset.mul_sum,mul_assoc]

omit [Fintype n] in
theorem familyColFactor (F:ℕ→PathMatrix l n)(c:ℕ→ℂ)(j:n)(k:ℕ):
    (∑' p:Σ i:l,(F k).Path i j,familyColPrice F c j ⟨k,p⟩)=‖c k‖*∑ i,absPrice (F k) i j:=by
  letI:∀ i,Fintype ((F k).Path i j):=fun i=>(F k).finite i j
  rw [tsum_fintype,Fintype.sum_sigma]
  simp only [familyColPrice,familyEntryPrice,familyCoef,absPrice,norm_mul,Finset.mul_sum,mul_assoc]

omit [Fintype l] [Fintype n] in
theorem familyEntryNonneg (F:ℕ→PathMatrix l n)(c:ℕ→ℂ)(i:l)(j:n)(p:FamilyEntry F i j):
    0≤familyEntryPrice F c i j p:=mul_nonneg (norm_nonneg _) ((F p.1).weight_nonneg _ _ _)

omit [Fintype l] in
theorem familyRowBound (F:ℕ→PathMatrix l n)(c:ℕ→ℂ)(r:ℕ→ℝ)
    (hr:∀k,0≤r k)(hs:Summable r)(hc:∀k,‖c k‖≤1)(hF:∀k,PathRow (F k) (r k))(i:l):
    Summable (familyRowPrice F c i) ∧ (∑' p,familyRowPrice F c i p)≤∑' k,r k:=by
  have hn(p:FamilyRow F i):0≤familyRowPrice F c i p:=familyEntryNonneg F c i _ _
  have hk(k:ℕ):(∑' p:Σ j:n,(F k).Path i j,familyRowPrice F c i ⟨k,p⟩)≤r k:=by
    rw [familyRowFactor]
    exact (mul_le_mul_of_nonneg_left (hF k i) (norm_nonneg _)).trans
      (by simpa using mul_le_mul_of_nonneg_right (hc k) (hr k))
  have hsum:Summable (familyRowPrice F c i):=by
    apply (summable_sigma_of_nonneg hn).mpr
    constructor
    · intro k
      letI:∀ j,Fintype ((F k).Path i j):=fun j=>(F k).finite i j
      exact (hasSum_fintype _).summable
    · apply hs.of_norm_bounded
      intro k
      rw [Real.norm_eq_abs,abs_of_nonneg (tsum_nonneg (fun p=>hn ⟨k,p⟩))]
      exact hk k
  refine ⟨hsum,?_⟩
  rw [hsum.tsum_sigma]
  exact Summable.tsum_le_tsum hk hsum.sigma hs

omit [Fintype n] in
theorem familyColBound (F:ℕ→PathMatrix l n)(c:ℕ→ℂ)(r:ℕ→ℝ)
    (hr:∀k,0≤r k)(hs:Summable r)(hc:∀k,‖c k‖≤1)
    (hF:∀k,PathRow (transposePath (F k)) (r k))(j:n):
    Summable (familyColPrice F c j) ∧ (∑' p,familyColPrice F c j p)≤∑' k,r k:=by
  have hn(p:FamilyCol F j):0≤familyColPrice F c j p:=familyEntryNonneg F c _ j _
  have hk(k:ℕ):(∑' p:Σ i:l,(F k).Path i j,familyColPrice F c j ⟨k,p⟩)≤r k:=by
    rw [familyColFactor]
    have h:=hF k j
    rw [absPrice_transposePath] at h
    exact (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans
      (by simpa using mul_le_mul_of_nonneg_right (hc k) (hr k))
  have hsum:Summable (familyColPrice F c j):=by
    apply (summable_sigma_of_nonneg hn).mpr
    constructor
    · intro k
      letI:∀ i,Fintype ((F k).Path i j):=fun i=>(F k).finite i j
      exact (hasSum_fintype _).summable
    · apply hs.of_norm_bounded
      intro k
      rw [Real.norm_eq_abs,abs_of_nonneg (tsum_nonneg (fun p=>hn ⟨k,p⟩))]
      exact hk k
  refine ⟨hsum,?_⟩
  rw [hsum.tsum_sigma]
  exact Summable.tsum_le_tsum hk hsum.sigma hs

omit [Fintype l] in
theorem familySignedSum (F:ℕ→PathMatrix l n)(c:ℕ→ℂ)(r:ℕ→ℝ)
    (hr:∀k,0≤r k)(hs:Summable r)(hc:∀k,‖c k‖≤1)
    (hF:∀k,PathRow (F k) (r k))(hw:∀k i j p,1≤(F k).weight i j p)(i:l)(j:n):
    Summable (familyCoef F c i j) ∧
      (∑' p,familyCoef F c i j p)=∑' k,c k*signed (F k) i j:=by
  have hp:Summable (familyEntryPrice F c i j):=by
    apply (summable_sigma_of_nonneg (familyEntryNonneg F c i j)).mpr
    constructor
    · intro k
      letI:=(F k).finite i j
      exact (hasSum_fintype _).summable
    · apply hs.of_norm_bounded
      intro k
      rw [familyEntryFactor,Real.norm_eq_abs,abs_of_nonneg
        (mul_nonneg (norm_nonneg _) (absPrice_nonneg _ _ _))]
      have hentry : absPrice (F k) i j≤r k :=
        (Finset.single_le_sum (f:=fun b:n=>absPrice (F k) i b)
          (fun b _=>absPrice_nonneg _ _ _) (Finset.mem_univ j)).trans (hF k i)
      exact (mul_le_mul_of_nonneg_left hentry (norm_nonneg _)).trans
        (by simpa using mul_le_mul_of_nonneg_right (hc k) (hr k))
  have hf:Summable (familyCoef F c i j):=by
    apply hp.of_norm_bounded
    intro p
    exact le_mul_of_one_le_right (norm_nonneg _) (hw p.1 i j p.2)
  refine ⟨hf,?_⟩
  rw [hf.tsum_sigma]
  apply tsum_congr
  intro k
  letI:=(F k).finite i j
  rw [tsum_fintype]
  simp only [familyCoef,signed,Finset.mul_sum]

theorem sandwichCountableRows (A:PathMatrix l m)(E:PathMatrix m m)(B:PathMatrix m n)
    (c:ℕ→ℂ)(a b q:ℝ)(ha:0≤a)(hb:0≤b)(hq:0≤q)(hl:q<1)
    (hA:PathBoth A a)(hB:PathBoth B b)(hE:PathBoth E q)(hc:∀k,‖c k‖≤1)
    (i:l)(j:n):
    (Summable (familyRowPrice (sandwichPath A E B) c i) ∧
      (∑' p,familyRowPrice (sandwichPath A E B) c i p)≤a*b/(1-q)) ∧
    (Summable (familyColPrice (sandwichPath A E B) c j) ∧
      (∑' p,familyColPrice (sandwichPath A E B) c j p)≤a*b/(1-q)):=by
  let r:=fun k:ℕ=>a*b*q^k
  have hr:∀k,0≤r k:=fun k=>by dsimp [r]; positivity
  have hs:Summable r:=(summable_geometric_of_lt_one hq hl).mul_left (a*b)
  have ht:(∑' k,r k)=a*b/(1-q):=by
    simp [r,tsum_mul_left,tsum_geometric_of_lt_one hq hl,div_eq_mul_inv]
  have hrow:=familyRowBound (sandwichPath A E B) c r hr hs hc
    (fun k=>(sandwichBoth A E B a b q ha hb hq hA hB hE k).1) i
  have hcol:=familyColBound (sandwichPath A E B) c r hr hs hc
    (fun k=>(sandwichBoth A E B a b q ha hb hq hA hB hE k).2) j
  rw [ht] at hrow hcol
  exact ⟨hrow,hcol⟩

end
end OriginalActualCompletePathMatrix948
#print axioms OriginalActualCompletePathMatrix948.sandwichSigned
#print axioms OriginalActualCompletePathMatrix948.sandwichBoth
#print axioms OriginalActualCompletePathMatrix948.familySignedSum
#print axioms OriginalActualCompletePathMatrix948.sandwichCountableRows
