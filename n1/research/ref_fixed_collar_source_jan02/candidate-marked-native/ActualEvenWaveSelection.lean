import ActualEvenMixedRead
import ActualEvenPhaseReceipts
import YM.CF.Song.Agape
set_option autoImplicit false
noncomputable section
namespace YM.CF.Haro.EvenSource
open YM.CF.Haro YM.CF.Scree.EvenSource YM.CF.Ione YM.CF.Tap YM.CF.Oath.SameTag
open Fock Pastry Scree Skye RG Finset Laurent Exa Tap
open scoped BigOperators Classical
variable {n:Side}

/-- The actual mixed wave read never sees the charged component. -/
lemma orbitPhasePlus (F:Cipher n):orbitPH (phasePlus F)=orbitPH F:=by
 ext i j
 exact neutralProof_mixed_coeff F i j

lemma stackPhasePlus (S:Finset (Hub n))(F:RegBudget n):
    StackL (fun i V=>phasePlus (F i V)) S=StackL F S:=by
 unfold StackL
 exact sum_congr rfl (fun i _=>orbitPhasePlus (F i 1))

/-- Projection is used only for the old price/read theorem, not for the
physical post-wave bank. All coefficients of F remain in that bank. -/
lemma axeEven(S:Finset (Hub n))(p:BudgetPoint)(M:Male)
    (F:RegBudget n){w h v:ℝ}(k:Lens v)
    (uS:EvenIncX (fun _=>True) F p w h)(s:liveB S)(pW:1≤w)
    (b:1≤p.power)(j:ℕ)(u:1≤j):
    let W:=heroP (StackL F S);
    AxisP W ∧ Mind (zeus j M W) ∧
      ‖zeus j M W‖≤v*((4:ℝ)^p.power*((2:ℝ)^p.power*(16*h)/w^2)):=by
 let G:RegBudget n:=fun i V=>phasePlus (F i V)
 have hG:IncX (fun _=>True) G p w h:=uS.projectNeutral (zero_le_one.trans pW)
 have hv:=Haro.axeK S p M G k hG s pW b j u
 have hs:StackL G S=StackL F S:=stackPhasePlus S F
 dsimp only at hv ⊢
 rwa [hs] at hv

lemma treeEvenK(S:Finset (Hub n))(p:BudgetPoint)(k:ℕ)(u:1≤k)(M:Male)
    {r w h:ℝ}(Z Q:ΘS r→RegBudget n)
    (uZ:∀ i,EvenIncX (fun _=>True) (Z i) p w h)
    (cZ:∀ X,Continuous fun i:ΘS r=> Z i X 1)
    (C:ℝ)(uC:Lens C)(s:liveB S)(hu:0<r)(ht:1≤w)(he:1≤p.power)
    (hv:C*((4:ℝ)^p.power*((2:ℝ)^p.power*(16*h)/w^2))≤r)
    (ell:∀ i:ΘS r,StackL (Q i) S= -(plankP n (riseV i))):
    ∃ i:ΘS r, NullW (potion k M (heroP (StackL (Z i+Q i) S))):=by
 let E(i:ΘS r):RegBudget n:=fun x V=>phasePlus (Z i x V)
 have hE(i):IncX (fun _=>True) (E i) p w h:=(uZ i).projectNeutral (zero_le_one.trans ht)
 have hC(X):Continuous fun i:ΘS r=> E i X 1:=phasePlus_continuous.comp (cZ X)
 obtain ⟨i,hi⟩:=Haro.treeK S p k u M E Q hE hC C uC s hu ht he hv ell
 refine ⟨i,?_⟩
 have hs:StackL (E i+Q i) S=StackL (Z i+Q i) S:=by
   rw [Haro.mark_T,Haro.mark_T,show StackL (E i) S=StackL (Z i) S from stackPhasePlus S (Z i)]
 rwa [hs] at hi
end YM.CF.Haro.EvenSource
