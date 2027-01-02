import ActualCanonicalMassRead
import ActualEvenFilmAt
import ActualEvenPhaseReceipts
set_option autoImplicit false
noncomputable section
namespace YM.CF.Haro.Charged
open Function Matrix Finset Lattice Laurent Next.Free Bloch Haro Prism Scree Fock Pastry Tulip Ione
open YM.CF.Tap.Charged YM.CF.Scree.EvenSource YM.CF.Beau.EvenSource
open scoped BigOperators Classical Matrix
variable {n:Side}

lemma samePair_neutral_zero (b:Bool)(A:ribbon (Single n))(h:Neutral A):
    samePair b A=0:=by
  ext i j
  unfold samePair
  simp only [Matrix.of_apply,Matrix.zero_apply]
  by_cases hij:i=j
  · rw [hij,Prism.port_eq,if_pos rfl]
  have hp:(b,i) ≠ (b,j):=by intro t; exact hij (congrArg Prod.snd t)
  have hphase:phaseWeight quarterRot ({(b,i),(b,j)}:Finset (LeanV (Single n))) = -1:=by
    cases b <;> simp [phaseWeight,quarterRot,Urn.turn,hp]
  have hA:phasePlus A=A:=by
    unfold phasePlus
    rw [h quarterRot]
    module
  rw [←hA,Prism.port_eq,if_neg hp,phasePlus_removed A _ hphase,mul_zero]

lemma canonicalRead_neutral (P:RG.BudgetPoint)(L j:ℕ)(M:Male)(q:ℝ)
    (A:RegBudget n)(h:∀ i,Neutral (A i 1)):
    canonicalMassRead P L j M q A=0:=by
  have hs(b:Bool):sameStackC A (Py.treeΘ P L) b=0:=by
    unfold sameStackC
    exact sum_eq_zero (fun i _=>samePair_neutral_zero b _ (h i))
  unfold canonicalMassRead rawMassSymbol
  rw [hs true,hs false]
  unfold massRead cookedSame
  simp [heroP,loft,tapH,matPH,rentH]

lemma canonicalRead_neutralInc (P:RG.BudgetPoint)(L j:ℕ)(M:Male)(q:ℝ)
    (A:RegBudget n)(h d:ℝ)(hh:IncX Utrue A P h d):
    canonicalMassRead P L j M q A=0:=by
  obtain ⟨v,b,c⟩:=hh.weight
  exact canonicalRead_neutral P L j M q A (fun i=>(b i).numberV 1)

/-- Real-linearity of the existing finite measured momentum functional:
each cooked projection is fixed at j,M,p. -/
lemma massRead_add (j:ℕ)(M:Male)(q:ℝ)(A B C D:Momentum→Pal):
    massRead j M q (A+B) (C+D)=massRead j M q A C+massRead j M q B D:=by
  unfold massRead cookedSame
  simp only [Pi.add_apply,Matrix.mul_add,Matrix.add_mul,Matrix.trace_add,Complex.add_re]
  rw [←add_div]
  apply congrArg (·/16)
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

lemma massRead_real_smul (j:ℕ)(M:Male)(q a:ℝ)(A B:Momentum→Pal):
    massRead j M q (a•A) (a•B)=a*massRead j M q A B:=by
  unfold massRead cookedSame
  simp only [Pi.smul_apply,Matrix.mul_smul,Matrix.smul_mul,Matrix.trace_smul,Complex.real_smul,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rw [mul_div,Finset.mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

-- Each bank-to-symbol operation is the actual finite owner extraction
-- followed by the literal linear centered Fourier read.
lemma rawMassSymbol_add (P:RG.BudgetPoint)(L:ℕ)(F G:RegBudget n)(b:Bool):
    rawMassSymbol P L (F+G) b=rawMassSymbol P L F b+rawMassSymbol P L G b:=by
  unfold rawMassSymbol sameStackC samePair
  have hp(i:Hub n):Matrix.of (fun x y=>portB ((F+G) i 1).val (b,x) (b,y)) =
      Matrix.of (fun x y=>portB (F i 1).val (b,x) (b,y))+
        Matrix.of (fun x y=>portB (G i 1).val (b,x) (b,y)):=by
    ext x y
    simp only [Matrix.of_apply,Matrix.add_apply,Pi.add_apply]
    unfold portB
    rw [act_add,inner_add_right]
  simp_rw [hp,sum_add_distrib]
  funext p
  unfold heroP loft tapH matPH rentH
  simp only [Pi.add_apply,map_add,smul_add,sum_add_distrib]
  split <;> simp_all [smul_add,sum_add_distrib,map_add]

lemma rawMassSymbol_real_smul (P:RG.BudgetPoint)(L:ℕ)(F:RegBudget n)(b:Bool)(a:ℝ):
    rawMassSymbol P L (a•F) b=a•rawMassSymbol P L F b:=by
  unfold rawMassSymbol sameStackC samePair
  have hp(i:Hub n):Matrix.of (fun x y=>portB ((a•F) i 1).val (b,x) (b,y)) =
      a•Matrix.of (fun x y=>portB (F i 1).val (b,x) (b,y)):=by
    ext x y
    simp only [Matrix.of_apply,Matrix.smul_apply,Pi.smul_apply]
    unfold portB
    rw [act_smul,inner_smul_right]
    rfl
  simp_rw [hp,←smul_sum]
  funext p
  unfold heroP loft tapH matPH rentH
  simp only [Pi.smul_apply,map_smul,smul_comm a,←smul_sum]
  split <;> simp_all [←smul_sum,smul_comm a,map_smul]

lemma canonicalRead_add (P:RG.BudgetPoint)(L j:ℕ)(M:Male)(q:ℝ)(F G:RegBudget n):
    canonicalMassRead P L j M q (F+G)=
      canonicalMassRead P L j M q F+canonicalMassRead P L j M q G:=by
  unfold canonicalMassRead
  simp_rw [rawMassSymbol_add]
  exact massRead_add _ _ _ _ _ _ _
lemma canonicalRead_real_smul (P:RG.BudgetPoint)(L j:ℕ)(M:Male)(q a:ℝ)(F:RegBudget n):
    canonicalMassRead P L j M q (a•F)=a*canonicalMassRead P L j M q F:=by
  unfold canonicalMassRead
  simp_rw [rawMassSymbol_real_smul]
  exact massRead_real_smul _ _ _ _ _ _

/-- The actual selected mass residual has measured mass read exactly
zero, with no change in original support or degree. -/
lemma residualMass_zero (P:RG.BudgetPoint)(L j:ℕ)(M:Male)(q:ℝ)(E:RegBudget n)
    (ht:canonicalMassRead P L j M q (@massBank n)=1):
    canonicalMassRead P L j M q
      (E-(canonicalMassRead P L j M q E)•massBank)=0:=by
  rw [sub_eq_add_neg,←neg_smul,canonicalRead_add,canonicalRead_real_smul,ht]
  ring

end YM.CF.Haro.Charged
