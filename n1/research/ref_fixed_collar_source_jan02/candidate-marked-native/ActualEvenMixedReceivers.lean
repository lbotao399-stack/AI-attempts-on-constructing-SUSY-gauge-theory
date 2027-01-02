import ActualEvenBase
import ActualEvenGroup
import YM.CF.Haro.Keeps
import ActualEvenPhaseReceipts
import ActualSameTagRiskReceiver

/-! Mixed proof receivers on a full even physical source. The phase
projection is applied only to the coefficient callback F, never to
the physical GramM, Girt.EvenSource.BaseEven, StageP, board, or selected measure. -/
set_option autoImplicit false
noncomputable section
namespace YM.CF.Haro.EvenSource
open Function Filter Metric Fir Lattice Laurent Next.Free Bloch Finset Lat Stationary Rush Cube Scroll SU Drapes Dial Paige Brace Vault Fock Tulip Font Spire Nacre Ember Pec
open Tap Hake Urn Yaw Levier Proa Rill Skye Precision Jet Scree Branch Laic
open Hake Haro Urn Matrix SU Prism
open Scree.EvenSource
open scoped Topology ContDiff BigOperators Matrix Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
variable {f:Side}
def mixedSource (F:InkD f):InkD f:=fun V=>phasePlus (F V)

lemma mixed_phase (i j:Single f):
    phaseWeight quarterRot ({(true,i),(false,j)}:Finset (Dwell f))=1 := by
  unfold phaseWeight
  rw [Finset.prod_insert (by simp),Finset.prod_singleton]
  simp [quarterRot,Urn.turn]

lemma mixed_port_same (F:InkD f)(V:Pane f)(i j:Single f):
    portB (mixedSource F V).val (true,i) (false,j)=
      portB (F V).val (true,i) (false,j) := by
  rw [port_eq,port_eq]
  simp only [Bool.true_eq_false,Prod.mk.injEq,false_and,if_false]
  unfold mixedSource
  rw [plus_coeff_selector,if_pos (mixed_phase i j)]

lemma mixed_char_same (F:InkD f)(V:Pane f)(r s:Rock f):
    CharM (mixedSource F) r s V=CharM F r s V := by
  ext i j
  exact mixed_port_same F V (r,i) (s,j)

lemma mixed_crib_same (F:InkD f)(V:Pane f)(r s:Rock f)(i j:SU.Slot):
    crib (mixedSource F) r s i j V=crib F r s i j V :=
  mixed_port_same F V (r,i) (s,j)

lemma mixedSource_bed {P:RG.BudgetPoint}{X:Hub f}{F:InkD f}
    (k:Finset (Dwell f)→ℝ)(hk:∀ K,0≤k K)(hb:∀ V,BedP P V F X k):
    ∀ V,BedP P V (mixedSource F) X k := by
  intro V h K
  by_cases he:phaseWeight quarterRot K=1
  · unfold mixedSource
    simp_rw [plus_coeff_selector,if_pos he]
    exact hb V h K
  · unfold mixedSource
    simp_rw [plus_coeff_selector,if_neg he]
    exact Prism.hail (by simpa using hk K)

lemma mixedSource_press {P:RG.BudgetPoint}{X:Hub f}{F:InkD f}{h v:ℝ}
    (he:EvenPressB P X F h v)(hh:0≤h):PressB P X (mixedSource F) h v :=
  he.projectNeutral hh

variable {c:Side}(G:Ratio c f){t:ℝ}(p:0<t)(W:Meter TailB G t)(F:InkD f)
variable (X:Hub f){P:RG.BudgetPoint}{h v':ℝ}(hp:EvenPressB P X F h v')(hh:0≤h)
variable (A B:Support (More f))(r s:Rock f)(i j:Rock c)

lemma mixed_lyric_same (U:Pane f)(Z:Rill.Arch G t):
    lyric G p W (mixedSource F) A B r s i j U Z =
      lyric G p W F A B r s i j U Z := by
  unfold lyric
  rw [mixed_char_same]

variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
variable {n:ℕ}{z:E}{u v w C':ℝ}
variable (U:E→Pane f)(V:E→Pane c)(Z:E→Rill.Arch G t)(T:Rill.Arch G t)
variable (C Q:Toll (Iota G))(a:Suite (badge _) (pinH G t true) (pinH G t false) A C (W (true,true) A))
variable (b:Suite (badge _) (pinH G t true) (pinH G t false) B Q (W (true,false) B))
lemma photonEven (g:Seat c→SU.E)(ξ:verQ G T)
    (L:Risk n (fun x=>fyL G true W (bring p (herb G (g∘(ratio G).parent) (Z x))) A r i)
      (fyL G true W (bring p T) A r i) z u v)
    (J:Risk n (fun x=>fyL G false W (bring p (herb G (g∘(ratio G).parent) (Z x))) B s j)
      (fyL G false W (bring p T) B s j) z u w)
    (E':Risk n (fun x=>CharM F r s (gauge (g∘(ratio G).parent) (U x)))
      (CharM F r s 1) z u C')
    (hT:Allows n (fun x=>mater (travel (gauge g (V x)) (node i.1)
      (shiftH (node i.1) (node j.1)))-1) z u)(ht:u≤1):
    ∀ x y:Slot,Allows n (fun t=>(lyric G p W F A B r s i j (U t) (Z t)-
      taxi (V t) i j (lyric G p W F A B r s i j 1 T)) x y) z
      ((1+wheel_l n)*θ_I n v C' w*u) := by
  have E0:Risk n (fun x=>CharM (mixedSource F) r s (gauge (g∘(ratio G).parent) (U x)))
      (CharM (mixedSource F) r s 1) z u C' := by simpa only [mixed_char_same] using E'
  have he:=Haro.photon G p W X (mixedSource F) (mixedSource_press hp hh) U V A B r s i j Z T C Q a b g ξ L J E0 hT ht
  simpa only [mixed_lyric_same] using he
end YM.CF.Haro.EvenSource
