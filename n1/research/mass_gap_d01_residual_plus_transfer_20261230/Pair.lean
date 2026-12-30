import MassLift.Readings
import MassLift.Cover

/-! Carry every zero-mass witness through the magnetic pair. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag
open LatticeDag.BoundsSplit LatticeDag.Compact
open XuGap.ActualFiniteSU2OverlapU01
variable {tr : Trajectory}
open LatticeGap.Xi (Auxiliary SepA tests corrA plusRaw plusSmear plusA PlusInA)
open LatticeDag.Xi (Tiny MassZero corr0 field0 PlusIn0 tiny_of_iterLim)
variable {P : Programme} {X : Auxiliary P} {D : Notes P.tr}
open LatticeGap.Xi (IsLimitA IsLimitP SepP)
open LatticeDag.Xi (rd)
variable {s : Selection P.R} {q e : ℕ → ℕ}
variable {ω ν : LatticeGap.Xi.Word (P.limit s).T.L → ℂ}

/-- Slot linearity, discharged by Periodic.corr_label. -/
def PairLinear (X : Auxiliary P) : Prop :=
  ∀ (i N : ℕ) (l₁ l₂ : Word) (V W : Label) (c : ℂ) (f : Test),
    X.corr i N (l₁ ++ (c • V + W, f) :: l₂) =
      c * X.corr i N (l₁ ++ (V, f) :: l₂) + X.corr i N (l₁ ++ (W, f) :: l₂)

def pairForm (lin : PairLinear X) (i N : ℕ) (f g : Test) :
    Third →ₗ[ℂ] Third →ₗ[ℂ] ℂ :=
  bilinearize (fun v w : Third => X.corr i N [(v.val,f), (w.val,g)])
    (fun v w c u => lin i N [] [(u.val,g)] v.val w.val c f)
    (fun u v w c => lin i N [(u.val,f)] [] v.val w.val c g)

/-- A common map on the two torus limits suffices. Neither positivity nor
a lower bound on the pair or on the magnetic vacuum is needed. -/
theorem carry_pair (a : IsLimitA s q e ω) (p : IsLimitP X s q e ν)
    (hq : StrictMono q) (he : StrictMono e) (o : Ordinary X s) (faith : Faithful s ω)
    (lin : PairLinear X) {V : Label} (hv : PlusIn0 X s V) {f g : Test} (fg : SepP X.d [f,g]) :
    Tiny fun i N => X.pair (s.p (q i)) (s.c (e N)) f g -
      X.corr (s.p (q i)) (s.c (e N)) [(V,f), (V,g)] := by
  obtain ⟨sol, y, hy, hV⟩ := zero_solution a hq he o faith hv
  let I (t : Indices) := s.p (q t.1)
  let N (t : Indices) := s.c (e t.2)
  let F (t : Indices) := pairForm lin (I t) (N t) f g
  have settled : ∀ v w, ∃ z, Tendsto (fun t => F t v w) stages (𝓝 z) :=
    fun v w => ⟨_, staged_limit (p [(v.val,f), (w.val,g)] fg)⟩
  have h1 : Tendsto (fun t : Indices => X.pair (I t) (N t) f g -
      F t (chart y) (chart y)) stages (𝓝 0) := by
    apply (bilinear_limit basis F settled hy hy).congr'
    filter_upwards [sol] with t ht
    exact congrArg (· - F t (chart y) (chart y))
      (cover_pair X (I t) (N t) _ ht.2 f g)
  have hs (W : Label) : Tendsto (fun t : Indices =>
        X.corr (I t) (N t) [(W,f), (W,g)]) stages
        (𝓝 (ν [((P.limit s).read W, f), ((P.limit s).read W, g)])) :=
    staged_limit (p [(W,f), (W,g)] fg)
  have h2 := hs (chart y).val
  rw [hV] at h2
  have h3 : Tendsto (fun t : Indices => F t (chart y) (chart y) -
      X.corr (I t) (N t) [(V,f), (V,g)]) stages (𝓝 0) := by
    have h4 := h2.sub (hs V)
    rw [sub_self] at h4
    exact h4
  apply tiny_stages.2
  simpa only [sub_add_sub_cancel, zero_add] using h1.add h3

#print axioms MassLift.PairLinear
#print axioms MassLift.pairForm
#print axioms MassLift.carry_pair

end MassLift
end
