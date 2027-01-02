import ActualEvenBase
import YM.CF.Vale.Sail
/-! Proof-only coefficient-zero shadow. It is never the physical board,
denZ, loam, partition or actual selected coefficient. -/
set_option autoImplicit false
noncomputable section
namespace YM.CF.Girt.EvenSource
open YM.CF.Girt Scree RG Wilson Lattice
variable {n:Side}

def geometryShadow (R:GramM n):GramM n:={R with F:=0,slip:=0,K:=0}
lemma shadowWard(R:GramM n)(H:EvenWard R):Ward (geometryShadow R):=by
  refine ⟨H.area,fun i=>⟨1,0,Vale.rinse i R.p 1⟩,
     fun i=>⟨1,0,Vale.rinse i R.p 1⟩,fun i=>⟨1,0,Vale.rinsed i R.p 1⟩⟩

variable {B C L M:Side}{j:ℕ}{ho:Odd L.val}
variable {Y:Pricing j L ho (Thread j)}{e:ℝ}
variable {P:Grasp Y B e}{G:Ratio (CSide M B) (mid C B)}
variable {R:GramM (mid C B)}{F₁:Scree.Loom (mid M B)}
variable {F₂:Scree.Loom (mid C B)}{q:Chi}{u:ℝ}
def shadowBase (X:BaseEven P G R F₁ F₂ q u):
    BaseL P G (geometryShadow R) F₁ F₂ q u where
  pearl:=X.pearl
  wear:=X.wear
  power:=X.power
  pe:=X.pe
  jpos:=X.jpos
  size:=X.size
  wick:=X.wick
  lift:=X.lift
  cap:=X.cap
  legal:=X.legal
  trial:=X.trial
  grant:=shadowWard R X.grant
end YM.CF.Girt.EvenSource
