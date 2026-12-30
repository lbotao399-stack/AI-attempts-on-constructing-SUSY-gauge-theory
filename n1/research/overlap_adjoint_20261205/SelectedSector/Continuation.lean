import SelectedSector.ReadChainLimit
import SelectedSector.OrderedSites

/-! Scalar continuation from ordered Euclidean points. The limiting
order is physical cutoff, physical period, point smearing, Laplace
polynomial, position quadrature and finally heat removal. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

variable {D K : Type*} {p : Filter D} {c : D → Filter K}
open NativeSchwartz
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : JointSpectrum H}
variable {ι : Type} (M : ι → OriginalU06HeatFamily851 S)

def pointData (M : ι → OriginalU06HeatFamily851 S) (Ω : H)
    (p : Filter D) (c : D → Filter K) (f : D → K → List (Insert ι) → ℂ) : Prop :=
  ∀ h (w : List (Node ι)), ∃ a : ℕ → ℂ,
    (∀ k, OrderedLimit p c (fun d t => f d t (place h k 0 w)) (a k)) ∧
      Tendsto a atTop (𝓝 ⟪Ω,walk M h Ω w⟫_ℂ)

abbrev Refinement (D : Type*) := ℕ × ℕ × ℕ × ℕ × D

def refinePeriod (p : Filter D) : Filter (Refinement D) :=
  atTop.curry (atTop.curry (atTop.curry (atTop.curry p)))

def refineCut (c : D → Filter K) (a : Refinement D) := c a.2.2.2.2

def continueWord (f : D → K → List (Insert ι) → ℂ) (a : Refinement D) (t : K)
    (l : List (Insert ι)) :=
  readChain a.2.1 a.2.2.1 l
    (fun w => f a.2.2.2.2 t (place a.1 a.2.2.2.1 0 w))

variable {Ω : H} {f : D → K → List (Insert ι) → ℂ}

theorem pointData.waits (u : pointData M Ω p c f) (h n j : ℕ) (l : List (Insert ι)) :
    OrderedLimit ((atTop:Filter ℕ).curry p) (fun a => c a.2)
      (fun a t => readChain n j l (fun w => f a.2 t (place h a.1 0 w)))
      ⟪Ω,laplaceChain M h n j Ω l⟫_ℂ := by
  rw [←readChain.inner]
  refine readChain.limit n j l (f:=fun (a : ℕ × D) t w => f a.2 t (place h a.1 0 w)) fun w => ?_
  obtain ⟨z,hz,tz⟩ := u h w
  exact OrderedLimit.prepend (a:=fun k d t => f d t (place h k 0 w)) hz tz

variable [CompleteSpace H]

theorem pointData.realTime (Ω : S.resolution.smooth) (u : pointData M Ω p c f)
    (l : List (Insert ι)) :
    OrderedLimit (refinePeriod p) (refineCut c) (fun a t => continueWord f a t l)
      ⟪(Ω:H),(chain (Insert.act M) Ω l:H)⟫_ℂ := by
  let v := fun h n j k d t => readChain n j l (fun w => f d t (place h k 0 w))
  refine OrderedLimit.prepend
    (a:=fun h (x : ℕ × ℕ × ℕ × D) => v h x.1 x.2.1 x.2.2.1 x.2.2.2)
    (c:=fun x => c x.2.2.2) (p:=atTop.curry (atTop.curry (atTop.curry p)))
    (fun h => ?_) (tendsto_const_nhds.inner (heatChain_same M l Ω))
  refine OrderedLimit.prepend
    (a:=fun n (x : ℕ × ℕ × D) => v h n x.1 x.2.1 x.2.2)
    (c:=fun x => c x.2.2) (p:=atTop.curry (atTop.curry p))
    (fun n => ?_) (tendsto_const_nhds.inner (meshChain.limit M h Ω l))
  exact OrderedLimit.prepend (a:=fun j (x : ℕ × D) => v h n j x.1 x.2)
    (c:=fun x => c x.2) (p:=atTop.curry p)
    (fun j => u.waits M h n j l) (tendsto_const_nhds.inner (laplaceChain.limit M h n Ω l))

#print axioms XuGap.SelectedSector.pointData
#print axioms XuGap.SelectedSector.Refinement
#print axioms XuGap.SelectedSector.refinePeriod
#print axioms XuGap.SelectedSector.refineCut
#print axioms XuGap.SelectedSector.continueWord
#print axioms XuGap.SelectedSector.pointData.waits
#print axioms XuGap.SelectedSector.pointData.realTime
end XuGap.SelectedSector
