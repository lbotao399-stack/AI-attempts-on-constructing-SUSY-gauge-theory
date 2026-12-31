import ActualDiagonalHistoryRealSeam432
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! Actual real enlarged principal cube |Re p_i|<2π. At every
actual positive block side L, principal line/box factors are
nonzero; all nonprincipal aliases are real physical punctures.
Works for special hard L=2 without artificial centered symmetry.
Native finite source candidate only. -/
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators
noncomputable section

def ActualHistoryRealCube432 (p:HistMomentum):Prop:=
  ∀i,(p i).im=0 ∧ |(p i).re|<2*Real.pi

theorem actualHistoryQZeroCoordinate432 (p:HistMomentum)
    (hp:ActualHistoryRealCube432 p)(i:Fin 4):
    histQ p i=0 ↔ p i=0:=by
  constructor
  · intro hq
    have he:Complex.exp (Complex.I*p i)=1:=sub_eq_zero.mp hq
    obtain ⟨k,hk⟩:=Complex.exp_eq_one_iff.mp he
    have hr:(p i).re=(k:ℝ)*(2*Real.pi):=by
      have h:=congrArg Complex.im hk
      simpa [Complex.mul_im,Complex.mul_re] using h
    have hk0:k=0:=by
      by_contra hn
      have h1:(1:ℤ)≤|k|:=by have hpos : 0 < |k| := abs_pos.mpr hn; omega
      have h1':(1:ℝ)≤|(k:ℝ)|:=by exact_mod_cast h1
      have hb:= (hp i).2
      rw [hr,abs_mul,abs_of_pos (by positivity : 0<2*Real.pi)] at hb
      have hπ:0<2*Real.pi:=by positivity
      nlinarith
    rw [hk0,Int.cast_zero,zero_mul] at hk
    exact (mul_eq_zero.mp hk).resolve_left Complex.I_ne_zero
  · intro hz
    simp [histQ,hz]

theorem actualHistoryRealCubeScale432 (L:ℕ)(hL:0<L)(p:HistMomentum)
    (hp:ActualHistoryRealCube432 p):ActualHistoryRealCube432 (histScale L p):=by
  intro i
  have hLc:0<(L:ℝ):=by exact_mod_cast hL
  constructor
  · simp [histScale,Complex.div_im,(hp i).1]
  · have he: (histScale L p i).re=(p i).re/(L:ℝ):=by
      simp [histScale,Complex.div_re,Complex.normSq]
      field_simp [hLc.ne'] <;> ring
    rw [he,abs_div,abs_of_pos hLc,div_lt_iff₀ hLc]
    have h1:1≤(L:ℝ):=by exact_mod_cast hL
    have hπ:0<Real.pi:=Real.pi_pos
    nlinarith [(hp i).2]

theorem actualHistoryRealCubeNeg432 (p:HistMomentum)
    (hp:ActualHistoryRealCube432 p):ActualHistoryRealCube432 (-p):=by
  intro i
  simpa using hp i

/-- The actual principal straight line sum cannot vanish on this
cube, including p_i=0. No division by q at zero. -/
theorem actualHistLinePrincipalNonzero432 (L:ℕ)(hL:0<L)(p:HistMomentum)
    (hp:ActualHistoryRealCube432 p)(i:Fin 4):
    histLine L (histScale L p) i≠0:=by
  by_cases h:p i=0
  · have he:histLine L (histScale L p) i=(L:ℂ):=by
      simp [histLine,histScale,h]
    rw [he]
    exact_mod_cast hL.ne'
  · intro hz
    apply h
    apply (actualHistoryQZeroCoordinate432 p hp i).mp
    rw [←actualHistLineQChain432 L hL p i,hz,mul_zero]

theorem actualHistBoxFactorLine432 (L:ℕ)(p:HistMomentum):
    histBox L p =
      ∏i:Fin 4,Complex.exp (-Complex.I*(((L-1)/2:ℕ):ℂ)*p i)*
        histLine L p i/(L:ℂ):=by
  unfold histBox
  apply Finset.prod_congr rfl
  intro i _
  congr 1
  unfold histLine
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [←Complex.exp_add]
  congr 1
  ring

theorem actualHistBoxPrincipalNonzero432 (L:ℕ)(hL:0<L)(p:HistMomentum)
    (hp:ActualHistoryRealCube432 p):
    histBox L (histScale L p)≠0:=by
  rw [actualHistBoxFactorLine432]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  exact div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _)
    (actualHistLinePrincipalNonzero432 L hL p hp i)) (by exact_mod_cast hL.ne')

/-- Actual alias still lies in the enlarged real cube. The
integer centered residue difference has magnitude at most L−1,
so the strict <2π numerator reserve survives division by L.
This retains the hard L=2 asymmetric alias exactly. -/
theorem actualHistoryAliasRealCube432 (L:ℕ)(hL:0<L)(p:HistMomentum)
    (hp:ActualHistoryRealCube432 p)(l:HistAlias L):
    ActualHistoryRealCube432 (histAliasMomentum L p l):=by
  intro i
  let c:ℕ:=(L-1)/2
  have hc:c<L:=by dsimp [c]; omega
  have hli:(l i).val<L:=(l i).isLt
  have hbound:|((l i).val:ℝ)-(c:ℝ)|≤(L:ℝ)-1:=by
    have hladd : ((l i).val:ℝ)+1≤(L:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hli
    have hcadd : (c:ℝ)+1≤(L:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hc
    have hl0 : 0≤((l i).val:ℝ) := by positivity
    have hc0 : 0≤(c:ℝ) := by positivity
    rw [abs_le]
    constructor <;> linarith
  have hLc:0<(L:ℝ):=by exact_mod_cast hL
  have hre:(histAliasMomentum L p l i).re=
      ((p i).re+(2*Real.pi)*((l i).val-(c:ℝ)))/(L:ℝ):=by
    simp [histAliasMomentum,c,Complex.div_re,Complex.mul_re,Complex.normSq,(hp i).1]
    field_simp [hLc.ne'] <;> ring
  constructor
  · simp [histAliasMomentum,Complex.div_im,Complex.mul_im,(hp i).1]
  · rw [hre,abs_div,abs_of_pos hLc,div_lt_iff₀ hLc]
    calc
      _≤|(p i).re|+|(2*Real.pi)*((l i).val-(c:ℝ))|:=abs_add_le _ _
      _<2*Real.pi*(L:ℝ):=by
        rw [abs_mul,abs_of_pos (by positivity : 0<2*Real.pi)]
        nlinarith [(hp i).2,mul_le_mul_of_nonneg_left hbound (by positivity : 0≤2*Real.pi)]

/-- Every actual nonprincipal alias in this cube has some
nonzero coordinate, hence nonzero q. No s≠0 on a complex locus. -/
theorem actualHistoryNonprincipalRealPuncture432
    (L:ℕ)(hL:0<L)(p:HistMomentum)(hp:ActualHistoryRealCube432 p)
    (l:HistAlias L)(hl:l≠histPrincipalAlias L hL):
    ActualHistoryRealPuncture432 (histAliasMomentum L p l):=by
  have hc:=actualHistoryAliasRealCube432 L hL p hp l
  constructor
  · exact fun i=>(hc i).1
  · obtain ⟨i,hi⟩:∃i,l i≠histPrincipalAlias L hL i:=by
      by_contra! h
      exact hl (funext h)
    refine ⟨i,?_⟩
    intro hq
    have hk:histAliasMomentum L p l i=0:=(actualHistoryQZeroCoordinate432 _ hc i).mp hq
    have hLc:(L:ℂ)≠0:=by exact_mod_cast hL.ne'
    have hz:p i+(2*Real.pi:ℂ)*((l i).val-(((L-1)/2:ℕ):ℂ))=0:=by
      exact (div_eq_zero_iff.mp hk).resolve_right hLc
    have hr:(p i).re=-(2*Real.pi)*((l i).val-(((L-1)/2:ℕ):ℝ)):=by
      have h:=congrArg Complex.re hz
      simp [Complex.mul_re] at h
      linarith
    have hval:(l i).val≠(L-1)/2 := by
      intro h
      apply hi
      apply Fin.ext
      simpa [histPrincipalAlias] using h
    have hneq : ((l i).val:ℤ)-(((L-1)/2:ℕ):ℤ)≠0 := by omega
    have h1:(1:ℤ)≤|((l i).val:ℤ)-(((L-1)/2:ℕ):ℤ)|:=by
      have hh : 0 < |((l i).val:ℤ)-(((L-1)/2:ℕ):ℤ)| := abs_pos.mpr hneq
      omega
    have h1':(1:ℝ)≤|((l i).val:ℝ)-(((L-1)/2:ℕ):ℝ)|:=by exact_mod_cast h1
    have hb:|(p i).re|<2*Real.pi:=(hp i).2
    rw [hr,abs_mul,abs_neg,abs_of_pos (by positivity : 0<2*Real.pi)] at hb
    nlinarith [Real.pi_pos]

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistoryNonprincipalRealPuncture432
