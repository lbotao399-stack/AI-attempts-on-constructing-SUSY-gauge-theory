import ActualBufferedMarkCore432
import ActualBufferedBorel432
import ActualPaperNativeOriginalEnvelopeComposition432
import YM.CF.Continuum.Algebra
import YM.CF.Continuum.MirrorGrid
import YM.Push.SECTOR_MEASURE.Bounds
import YM.Push.SECTOR_MEASURE.Decompose
/-! Actual literal Buffered.Reflection physical support declarations
and Buffered.Mark AtSupport core (non-reflected) only. -/
set_option autoImplicit false
noncomputable section
namespace YM.CF.Buffered
open Function Fock NormedSpace SU Lat Lattice Finset Cube Spire MeasureTheory Branch Reflect Window Wilson Rush Peaks Scroll
open Phase Skye Pastry Tulip Dial Paige Push.SectorMeasure Scree RG
open Reed (Fine think)
open scoped Topology BigOperators InnerProductSpace Matrix MatrixOrder Kronecker Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra

variable (n : Side)
def sitesIn (S : Support (More n)) : Finset (Site n) := univ.filter fun x => node x ∈ S
def modesIn (S : Support (More n)) := Window.matterSet n (sitesIn n S)
variable {n}
@[simp] lemma sites_at (S : Support (More n)) (x) : x∈ sitesIn n S ↔ node x ∈ S := by simp [sitesIn]
@[simp] lemma modes_at (S : Support (More n)) (x : Single n) : x∈ modesIn n S ↔ node x.1.1∈ S := by
  rw [modesIn, mem_matterSet, sites_at]
lemma modes_monotone : Monotone (modesIn n) := by intro S T h x; simp only [modes_at]; exact fun k=> h k
lemma modes_univ (n : Side) : modesIn n univ= univ := by ext; simp
section
variable {n:Side}
abbrev Fields (n : Side) := Pane n × Pane n
abbrev Mark (n : Side) := Fields n → FC (Single n)
def toMark (P : Evaluation n) : Mark n := fun V=> P V.1
structure AtSupport (b : Bool) (S : Support (More n)) (P : Mark n) : Prop where
  env : Envelope P
  dep (x y : Fields n) : Agrees S x.1 y.1 → Agrees S x.2 y.2 → P x=P y
  allV (x : Fields n) : Fine (Tset n) (modesIn n S) b (P x)
namespace AtSupport
variable {b c : Bool} {S T : Support (More n)} {P Q : Mark n}
theorem mono (p : AtSupport b S P) (h : S ⊆ T) : AtSupport b T P :=
  ⟨p.env,fun _ _ u v=> p.dep _ _ (agrees_mono u h) (agrees_mono v h), fun x => Window.fine_enlarge (modes_monotone h) (p.allV x)⟩
lemma oneM (S : Support (More n)) : AtSupport false S 1 := ⟨⟨measurable_const,‖(1:FC (Single n))‖,fun _=>le_rfl⟩,fun _ _ _ _ => rfl, fun _=>Fine.one⟩
lemma mulM (p : AtSupport b S P) (q : AtSupport c S Q) : AtSupport (b.xor c) S (P*Q) := ⟨env_mult p.env q.env,fun _ _ u v=>congrArg₂ (α:=FC (Single n)) (β:=FC (Single n)) (·*·) (p.dep _ _ u v) (q.dep _ _ u v), fun i=> (p.allV i).grow (q.allV i)⟩
lemma addM (p : AtSupport b S P) (q : AtSupport b S Q) : AtSupport b S (P+Q) := by
  obtain ⟨C, hC⟩:=p.env.cost
  obtain ⟨D, hD⟩:=q.env.cost
  refine ⟨⟨p.env.meas.add q.env.meas,C+D,?_⟩,fun _ _ u v=>congrArg₂ (α:=FC (Single n)) (β:=FC (Single n)) (·+·) (p.dep _ _ u v) (q.dep _ _ u v),fun i=>(p.allV i).add (q.allV i)⟩
  intro x
  exact (norm_add_le (P x) (Q x)).trans (add_le_add (hC x) (hD x))
lemma smulM (p : AtSupport b S P) (z : ℂ) : AtSupport b S (z • P) := ⟨Paper.actualPaperNativeEnvelopeComp432 P p.env (fun a=>z • a) ((continuous_const (y:=z)).smul continuous_id), fun _ _ u v=>congrArg (fun t:FC (Single n)=> z • t) (p.dep _ _ u v), fun i=> (p.allV i).scale _⟩
lemma zeroM : AtSupport b S (0 : Mark n) := ⟨⟨measurable_const,‖(0:FC (Single n))‖,fun _=>le_rfl⟩,fun _ _ _ _=> rfl, fun _=> Fine.empty _⟩
lemma fromEval (F : Evaluation n) (p : Envelope F) (t : Lattice.LocalOn S F) (f : ∀ x,Fine (Tset n) (modesIn n S) b (F x)) : AtSupport b S (toMark F) := ⟨Env.along p measurable_fst, fun _ _ u _ => t _ _ u, fun _=> f _⟩
end AtSupport
end
end YM.CF.Buffered
#print axioms YM.CF.Buffered.modes_monotone
#print axioms YM.CF.Buffered.AtSupport.fromEval
