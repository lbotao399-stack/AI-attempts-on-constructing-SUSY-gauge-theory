import SparseRunning.OnePair

/-! Choose two fixed directions of the charged plane after selection. No covariance of a single line under the dilation is assumed. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeDag LatticeDag.Flow
open scoped SchwartzMap ComplexConjugate
open GoT GoT.Theory LatticeGap LatticeGap.Xi
open LatticeDag.Xi LatticeDag.FieldNodes LatticeDag.Charges LatticeDag.WardLabels
open LatticeDag.Action LatticeDag.Decay LatticeDag.RingSplit
open LatticeDag.RingSplit.FreeModel (freeM)
open LatticeDag.NameList SparseRunning
namespace ChargedWave

def InPlane (n : Names) (v : Label) : Prop :=
  ∃ x y : ℂ, v = x • n.φ + y • n.φb

def Pair (P : Programme) (n : Names) : Prop :=
  ∀ s, EnergyZero (P.limit s).T → ∃ f g : Test, TimeOrdered ![f,g] ∧
    ∃ v w : Label, InPlane n v ∧ InPlane n w ∧ ∃ h : ℝ, 0 < h ∧
      rawBlocks s 0 v w f g h (window (P.limit s).T) ∧ rawHigh s 0 v w f g h

def Eligible (T : Theory) (u : T.L) : Prop := u ∈ T.dim 6 ∧ T.par u = u

def Visible (P : Programme) : Prop :=
  ∀ s, EnergyZero (P.limit s).T → ∃ f g : Test, TimeOrdered ![f,g] ∧
    ∃ v w : Label, Eligible (P.limit s).T ((P.limit s).read v) ∧
      Eligible (P.limit s).T ((P.limit s).read w) ∧ ∃ h : ℝ, 0 < h ∧
      SparseRunning.TraceTest (lengthBound (P.limit s).T) (observe s.S v w f g h)

variable {P : Programme} {E : Euclid P} {n : Names}

theorem from_pair (a : NativePair P n) : Pair P n := by
  intro s t
  obtain ⟨f,g,o,h,p,b⟩ := a s t
  exact ⟨f,g,o,n.φ,n.φb,⟨1,0,by simp⟩,⟨0,1,by simp⟩,h,p,b⟩

theorem eligible (names : Named P n) (ch : ChiralLabels P)
    (s : Selection P.R) (e : EnergyZero (P.limit s).T) {v : Label} (p : InPlane n v) :
    Eligible (P.limit s).T ((P.limit s).read v) := by
  obtain ⟨a,b,rfl⟩ := p
  rw [map_add, map_smul, map_smul, (names s).φ, (names s).φb]
  refine ⟨Submodule.add_mem _ (Submodule.smul_mem _ a (ch s e).φ_dim.1)
    (Submodule.smul_mem _ b (ch s e).φ_dim.2),?_⟩
  have x : (P.limit s).T.par (P.limit s).T.φ = (P.limit s).T.φ := ((ch s e).φ_scalar _).1
  have y : (P.limit s).T.par (P.limit s).T.φb = (P.limit s).T.φb := ((ch s e).φ_scalar _).2
  rw [map_add,map_smul,map_smul,x,y]

theorem visible (l : LatticeFacts P E) (c : ClosedLeaves) (chosen : Chosen P E)
    (frame : ShortDistanceFrame freeM P) (names : Named P n)
    (ch : ChiralLabels P) (v : Pair P n) : Visible P := by
  intro s e
  obtain ⟨F, _, _, _⟩ := frame s e (built l c chosen s).rotations
  obtain ⟨f,g,o,x,y,hx,hy,h,hp,z⟩ := v s e
  rw [window,min_eq_left (uniform F)] at z
  exact ⟨f,g,o,x,y,eligible names ch s e hx,eligible names ch s e hy,h,hp,
    (raw_iff _ _ _ _ _ _ _ o _).mp z⟩

end ChargedWave

#print axioms ChargedWave.from_pair
#print axioms ChargedWave.eligible
#print axioms ChargedWave.visible
