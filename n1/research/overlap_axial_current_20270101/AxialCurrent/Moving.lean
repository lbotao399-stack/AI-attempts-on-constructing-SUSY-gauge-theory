import AxialCurrent.Euler
import AxialCurrent.Radial
import ChargedWave.Direction

/-! The original high samples alone exclude a plane of stationary fields. The two regressors in the sample can be different. -/

noncomputable section

open Filter Topology Set Function
open Complex Matrix GoT GoT.Theory LatticeGap LatticeGap.Xi
open LatticeDag LatticeDag.FieldNodes
open scoped SchwartzMap ComplexConjugate
open MeasureTheory LatticeDag.Action LatticeDag.Charges LatticeDag.WardLabels
open LatticeDag.Xi LatticeDag.Decay
open LatticeDag.Flow LatticeDag.NameList SparseRunning
namespace AxialCurrent

variable {P : Programme} {E : Euclid P} {n : Names}

theorem moves (l : LatticeFacts P E) (c : ClosedLeaves) (ch : Chosen P E)
    (words : SeparatedWords P E) (s : Selection P.R)
    {f g : Test} (o : TimeOrdered ![f,g]) {V W : Label} {h : ℝ} (p : 0 < h)
    (sample : rawHigh s 0 V W f g h)
    (even : (P.limit s).T.par ((P.limit s).read V) = (P.limit s).read V)
    (dv : ∀ μ, (P.limit s).T.der μ ((P.limit s).read V) = 0)
    (dw : ∀ μ, (P.limit s).T.der μ ((P.limit s).read W) = 0) : False := by
  have live : ¬ Flow.Small (observe s.S V W f g h) :=
    (high_iff (successive s V W o h)).mp ((high_equiv ..).mp sample)
  have B := built l c ch s
  have cl := clauses (l.points s) (l.trans s) (l.rot s) (l.der s) B
  obtain ⟨e,he,hω⟩ := ChargeWitness.exists_limitA words s B
  have R := rep_of_limit words s B strictMono_id he hω
  have L := local_of_limit l c ch words s strictMono_id he hω
  let ω := ChargeWitness.functional (kernelOf (E.G s) (P.limit s) B.onto)
  have sep : SepA [f,g] := sepA_two.mpr ⟨o.1 0,o.1 1,Set.disjoint_left.2
    fun x hx hy => lt_irrefl _ (o.2 0 1 (by decide) x hx x hy)⟩
  let H := fun r : ℝ => ((r : ℂ)^2)⁻¹ *
    ω [((P.limit s).read V,dilate r f),((P.limit s).read W,dilate r g)]
  have same : observe s.S V W f g h = fun m => H (radius h m) := by
    funext m
    simp only [observe,H,LatticeDag.Decay.value B R V W (timeOrdered_dilate o (radius_pos h m)),ω]
  apply live
  rw [same]
  exact radial_small (H := H) (fun _ hr => stationary_slope cl R L dv dw even sep hr) p

theorem plane_moves (l : LatticeFacts P E) (c : ClosedLeaves) (ch : Chosen P E)
    (words : SeparatedWords P E) (named : Named P n) (pick : ChargedWave.Pair P n)
    (s : Selection P.R) (e : EnergyZero (P.limit s).T)
    (u : (P.limit s).T.par (P.limit s).T.φ = (P.limit s).T.φ)
    (v : (P.limit s).T.par (P.limit s).T.φb = (P.limit s).T.φb)
    (a : ∀ μ, (P.limit s).T.der μ (P.limit s).T.φ = 0)
    (b : ∀ μ, (P.limit s).T.der μ (P.limit s).T.φb = 0) : False := by
  obtain ⟨f,g,o,V,W,⟨x,y,rfl⟩,⟨z,w,rfl⟩,h,p,-,hi⟩ := pick s e
  refine moves l c ch words s o p hi ?_ ?_ ?_
  all_goals simp only [map_add,map_smul,(named s).φ,(named s).φb,u,v,a,b,smul_zero,zero_add,forall_const]

end AxialCurrent

#print axioms AxialCurrent.moves
#print axioms AxialCurrent.plane_moves
