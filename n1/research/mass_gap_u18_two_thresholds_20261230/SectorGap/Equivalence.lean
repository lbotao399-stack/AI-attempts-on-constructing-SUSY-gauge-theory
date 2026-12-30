import SectorGap.SharpCost
import LatticeDag.Selection

/-!
# Sharpness on an arbitrary family of selections

This alternative characterization applies when compactness and a
decomposed reconstruction on every selection are already available.
Two-point estimates in L² of the vacuum parameter then suffice. The
labels and limiting matrix may depend on the selection.
-/

noncomputable section
open scoped Topology
open Filter MeasureTheory GoT LatticeGap LatticeDag LatticeDag.FieldNodes

namespace SectorGap.Point

structure Reconstruction (S : Schwinger) where
  G : Points
  o : Ops
  p : PointClauses S G o
  star : o.star = NameList.ρ
  M : Mixture
  built : Built S G o M
  ops : Operators M.T
  D : Decomposition M.T
  dec : Decomposes D
  Y : D.Λ → Family M.T.L
  laws : ∀ᵐ a ∂D.μ, ∀ k V, Continues (D.F a).theory V (Y a k V)

variable {S : Schwinger}

def MeanSquare (A : Reconstruction S) : Prop :=
  ∃ V L, valid V L ∧ ∀ ε > 0, ∃ r s, fit r s ε ∧
    (∑ i, error A.M A.D A.Y V L r s i) < ε

theorem necessary (A : Reconstruction S)
    (h : Tests (Profiles.evaluate A.G) A.o.star) : MeanSquare A := by
  refine ⟨h.V,h.L,⟨h.dim,h.det,h.block⟩,fun ε hε => ?_⟩
  have a : Tendsto Profiles.width atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨n,r,s,d,e⟩ := ((h.shrink.eventually_lt_const hε).and
    ((h.smaller.eventually_lt_const hε).and
    ((Metric.tendsto_nhds.1 h.ratio ε hε).and (a.eventually_lt_const hε)))).exists
  have f := sharp_price A.built A.ops A.dec A.laws h.V h.L
    (h.small_r n).1 (h.small_s n).1
  exact ⟨_,_,⟨h.small_r n,h.small_s n,r.le,s.le,d.le⟩,
    lt_of_le_of_lt ((f.1 (h.t n)).trans (h.bound n)) e⟩

variable {tr : Trajectory} {R : Renormalization tr}

theorem sub_bounds (h : Bounds R) {p c : ℕ → ℕ} (hp : StrictMono p) (hc : StrictMono c) :
    Bounds (R.sub p c hp hc) := by
  intro k V ρ ε e
  obtain ⟨C,u,g⟩ := h k V ρ ε e
  refine ⟨C,u,?_⟩
  filter_upwards [hp.tendsto_atTop.eventually g] with i hi
  exact hc.tendsto_atTop.eventually hi

/-- Refine *both* sequences, preserving the order of the limits. -/
def refineBoth {p c : ℕ → ℕ} {hp : StrictMono p} {hc : StrictMono c}
    (s : Selection (R.sub p c hp hc)) : Selection R where
  p := p ∘ s.p
  c := c ∘ s.c
  hp := hp.comp s.hp
  hc := hc.comp s.hc
  S := s.S
  limit := s.limit

theorem back {f : Stage → Prop} {p c : ℕ → ℕ} (hp : StrictMono p) (hc : StrictMono c)
    (h : ∀ᶠ z in layers, f (z.1,p z.2.1,c z.2.2)) :
    ∃ᶠ z in layers, f z := by
  unfold layers at *
  simp only [eventually_curry_iff] at h
  rw [frequently_curry_iff]
  apply Eventually.frequently
  filter_upwards [h] with k hk
  rw [frequently_curry_iff]
  exact hp.tendsto_atTop.frequently (hk.mono fun _ hl =>
    hc.tendsto_atTop.frequently hl.frequently).frequently

theorem sufficient (b : Bounds R)
    (h : ∀ s : Selection R, ∃ A : Reconstruction s.S, MeanSquare A) : Regulator R := by
  intro p c hp hc
  obtain ⟨s⟩ := LatticeDag.compactness _ _ (sub_bounds b hp hc)
  obtain ⟨A,V,L,v,u⟩ := h (refineBoth s)
  refine ⟨V,L,v,fun ε he => ?_⟩
  obtain ⟨r,d,f,z⟩ := u ε he
  have l := (sharp_price A.built A.ops A.dec A.laws V L f.1.1 f.2.1.1).2
  obtain ⟨t,ht⟩ := (l.eventually_lt_const z).exists
  rw [A.star] at ht
  refine ⟨r,d,t+1,f,back s.hp s.hc ?_⟩
  have g := price_limit s.limit A.p V L f.1.1 f.2.1.1 (t+1)
  exact (g.eventually_lt_const ht).mono fun _ hx => hx.le

theorem equivalent (b : Bounds R) (A : ∀ s : Selection R, Reconstruction s.S) :
    Regulator R ↔ ∀ s : Selection R, MeanSquare (A s) := by
  refine ⟨fun g s => ?_,fun h => sufficient b fun s => ⟨A s,h s⟩⟩
  obtain ⟨t⟩ := extract g s (A s).p (A s).star
  exact necessary _ t

end SectorGap.Point

#print axioms SectorGap.Point.necessary
#print axioms SectorGap.Point.sub_bounds
#print axioms SectorGap.Point.back
#print axioms SectorGap.Point.sufficient
#print axioms SectorGap.Point.equivalent
