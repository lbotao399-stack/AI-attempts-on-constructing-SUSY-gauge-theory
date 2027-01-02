import ActualEvenGaussReceiver
import ActualEvenRawConeSigned
import ActualEvenResidualSigned
import ActualEvenCombinedReceipt
/-! Actual full source assembly at the point where original Lune.baudU
passes direct budget and Wisp to Ione.zeal_P. Uncompiled source draft. -/
set_option autoImplicit false
noncomputable section
namespace YM.CF.Ione.EvenSource
open YM.CF.Ione YM.CF.Scree.EvenSource YM.CF.Vow.EvenSource YM.CF.Larch.EvenSource
open RG Skye Scree Vow Larch Bake Lilt Rue Trees
variable {n:Side}
variable (P:BudgetPoint) (F E:Pax n) (K:Cusp n)
variable {h γ c d KU mr pr nr rr:ℝ}
variable (Er Em Ep En:RegBudget n) (Km Kp Kn:Cusp n)
variable (cm cp cn:Aura n→ℝ) (L:blazeK n)
variable (u:EvenIncX (fun _=>False) (Er+Em+Ep+En) P h rr)
variable (q:AnukEven (Km+Kp+Kn) (cm+cp+cn) P h)
variable (hr:∀ i:Seat n,tallB (cm+cp+cn) P.B (P.supportExponent+1+1) i≤mr+pr+nr)
variable (hh:∀ V:Orbit n,FleetS P.threshold V.1→
    exponentL P (Er+Em+Ep+En) V.1 + fuelV P (Km+Kp+Kn) V=coldE P E V)
variable (s:Sym_P (numbD (Er+Em+Ep+En))) (mono:Mono_W (Km+Kp+Kn))
variable (W:EvenWisp P F E h γ c d) (B:EvenArmsK P K L h)
variable (hf:Sym_a F) (he:Sym_a E) (hk:ZealQ K) (h1:1≤h)
variable (hl:∀ i:Seat n,tallB (Vow.hymn L) P.B (P.supportExponent+1+1+1) i≤KU)

/-- One genuine residual ledger plus all three direct banks and complete
force owner, no further sector price or new physical source. -/
lemma assembleEvenGauss:
    GaussEven P F K h (pack_Q P.order*(mr+pr+nr)+c) KU
      (wren_K P.order P.power*rr+reserveT P.power P.order P.B 1*(3*d)) γ:=by
  exact zealEven P E F K W B (Er+Em+Ep+En) hh h1 s mono hf hk he q hr hl u
end YM.CF.Ione.EvenSource
