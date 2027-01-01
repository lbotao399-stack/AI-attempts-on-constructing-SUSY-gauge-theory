import ActualPaperNativeRootedPhysicalMoves432
import ActualPaperNativeRootedIonicMintPrefix432
import ActualPaperNativePhysicalHoloPrefix432
namespace Paper.NativeStartupPrefix432
open YM YM.CF YM.CF.Cube YM.CF.Skye YM.CF.Scree YM.CF.Skye YM.CF.Tulip YM.CF.Laic YM.CF.Cascade YM.CF.Spire YM.RG YM.Lattice YM.WilsonStartup YM.Ac
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 900000
variable {n:Side}
/-! Literal Cost/Charged/Both from Budget.Correction and the exact
Ione.Cover Utrue, Song.Rise treeΘ source-prefix definitions.
The actual scalar regular/force arrays satisfy the named original IncX
and Dark, while Ionic and Mint use their exact parsed prefix types, not
the unavailable full original Beau/Haro modules. -/
abbrev Utrue : Sweep n→Prop:=fun _=>True
abbrev treeΘ (P:BudgetPoint)(L:ℕ):Finset (Scree.Hub n):=
  Finset.univ.filter fun i=>Paper.NativeBeauPrefix432.Pave P L i.val.2
section Cost
variable (p:BudgetPoint)(I:Interest n)(j L:ℕ)(h a:ℝ)
structure Cost (F:Corr n):Prop where
  inc:IncX Utrue F.1 p h a
  dark:Dark Utrue F.2 p h a
structure Charged (F:Corr n):Prop extends Cost p h a F where
  dawn:Paper.NativeBeauPrefix432.Ionic p L F.1
  warp:Paper.NativeHaroPrefix432.mintv (treeΘ p L) j I.M F.1
end Cost
def Both {X:Type*}(P:X→Prop)(u:Pair X):=P u.1∧P u.2
/-- Old loan uses padded price exponent a+1; actual rooted force Dark
uses a. The exact original PacketCost hypotheses are monotone here. -/
theorem actualPaperNativeLoanDown432(b:BudgetPoint)(l σ κ γ:ℝ)(h:Start.Loan b l σ κ γ):
    Start.PacketCost b σ b.supportExponent γ:=by
  refine ⟨b.exponent_pos.le,h.packets.room,?_⟩
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
    (by positivity)).trans h.packets.bids
theorem actualPaperNativeRootedCharged432(k pwr:ℕ):
    ∃C δ:ℝ,0<C∧0<δ∧δ≤1∧
      ∀b:BudgetPoint,b.order=k→b.power=pwr→b.threshold≤δ→2≤b.B→
      ∀(n:Side)(c:Clip),Decent c b→∀z:ℂ,∀r l σ κ γ h a:ℝ,
      Start.Loan b l σ κ γ→l≤z.re→
      (4*Fintype.card PlaqAxes:ℝ)*(Start.overhead b*(‖z.re‖*C*b.threshold^5))≤a→
      (4*Fintype.card PlaqAxes:ℝ)*(Start.overhead b*(‖z.im‖*C*b.threshold^5))≤a→
      Real.exp γ-1≤a→∀(I:Interest n)(j L:ℕ),
      Both (Charged b I j L h a) (actualPaperNativePhysicalSmoothStart432 c b r z):=by
  obtain ⟨C,δ,hC,hδ,hδ1,hInc⟩:=actualPaperNativeRootedPhysicalInc432 k pwr
  refine ⟨C,δ,hC,hδ,hδ1,fun b hb hp hd hB n c hc z r l σ κ γ h a hL hl hRe hIm hForce I j L=>?_⟩
  have hDark(part:Bool):Dark (fun _=>True)
      (fun X U=>actualPaperNativeMold432 n
        (if part then (actualPaperNativeRootedForceComplex432 c b z r X U.1).im
          else (actualPaperNativeRootedForceComplex432 c b z r X U.1).re)) b h a:=by
    have hD:=actualPaperNativeRootedPhysicalDark432 (n:=n) b c z r l σ κ γ h hc hL hl
      (actualPaperNativeLoanDown432 b l σ κ γ hL) part
    rcases hD with ⟨⟨v,hv,hs⟩,hf⟩
    exact ⟨⟨v,hv,fun o=>(hs o).trans hForce⟩,hf⟩
  have hI(β:ℝ)(hβ:(4*Fintype.card PlaqAxes:ℝ)*(Start.overhead b*(‖β‖*C*b.threshold^5))≤a):
      IncX (fun _=>True) (actualPaperNativeRootedRegArray432 (n:=n) c β) b h a:=by
    rcases hInc b hb hp hd hB n c hc.direct β h with ⟨⟨v,hv,hs⟩,hf⟩
    exact ⟨⟨v,hv,fun o=>(hs o).trans hβ⟩,hf⟩
  constructor
  · refine ⟨⟨hI z.re hRe,?_⟩,Paper.NativeBeauPrefix432.actualRootedIonicPrefix432 c z.re b L j I.M,
      Paper.NativeHaroPrefix432.actualRootedMintPrefix432 c z.re (treeΘ b L) j I.M⟩
    exact hDark false
  · refine ⟨⟨hI z.im hIm,?_⟩,Paper.NativeBeauPrefix432.actualRootedIonicPrefix432 c z.im b L j I.M,
      Paper.NativeHaroPrefix432.actualRootedMintPrefix432 c z.im (treeΘ b L) j I.M⟩
    exact hDark true
end
end Paper.NativeStartupPrefix432
#print axioms Paper.NativeStartupPrefix432.actualPaperNativeLoanDown432
#print axioms Paper.NativeStartupPrefix432.actualPaperNativeRootedCharged432
