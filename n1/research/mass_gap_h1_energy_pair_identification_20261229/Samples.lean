import XuGap.PairUnit
import XuGap.ChartMotion
import XuGap.SliceAlgebra

/-!
# The ordered product sequence on a chart

Pass to sums on the common core before taking the limit. This permits
arbitrary mixtures of even and odd insertions without permuting fields.
-/
noncomputable section
open Filter Topology
namespace XuGap.EnergyPair

set_option maxHeartbeats 700000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H}
    {A B : ℕ → CoreField J.resolution.smooth} {P Q : ℝ → H →L[ℂ] H}

def Sampled (A : ℕ → CoreField J.resolution.smooth) (P : ℝ → H →L[ℂ] H) : Prop :=
  (∃ k K, ∀ n, SliceGrowth ((A n).corner physicalUnit) k K) ∧
    ∀ c, Tendsto (fun n => (A n).corner physicalUnit c) atTop (𝓝 (P c))

theorem Sampled.plus (a : Sampled A P) (b : Sampled B Q) :
    Sampled (fun n => (A n).plus (B n)) (P+Q) := by
  obtain ⟨⟨k,K,h⟩,g⟩ := a
  obtain ⟨⟨l,L,h'⟩,g'⟩ := b
  refine ⟨⟨max k l,K+L,fun n => ?_⟩,fun c => ?_⟩
  · rw [CoreField.corner_plus]
    exact (h n).add (h' n)
  · simp only [CoreField.corner_plus,Pi.add_apply]
    exact (g c).add (g' c)

variable {Λ ι : Type} [Group Λ] [TopologicalSpace Λ]
    {Z : ContinuumSector J Λ ι} {x y : Spatial} {p q : Bool} {σ : ℝ}
    {b : ContDiffBump (0:ℝ)}

theorem pair_samples (d : FieldApprox Z physicalUnit σ p P)
    (f : FieldApprox Z physicalUnit σ q Q) (hs : 6*(σ+b.rOut) < ‖y-x‖) :
    Sampled (fun n => ((d.A n).placed physicalUnit x).product ((f.A n).placed physicalUnit y))
      (J.atPair physicalUnit x y P Q) := by
  refine ⟨?_,d.pair_limit f hs⟩
  let m := max d.k f.k
  let K := max d.K f.K
  obtain ⟨k,B,t⟩ := pairCost_exists J m b ((d.growth 0).nonneg.trans (le_max_left _ f.K))
  let W (n : ℕ) : PolynomialPair J physicalUnit m K b :=
    Z.spaced physicalUnit (d.radius n) (f.radius n) hs
      ((d.growth n).enlarge (le_max_left _ _) (le_max_left _ _))
      ((f.growth n).enlarge (le_max_right _ _) (le_max_right _ _))
  exact ⟨k,B,fun n => t.growth physicalUnit (W n)⟩

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {F : PointMultiplet Z.fields.susy V τ} (C : MultipletChart Z F)

def tagged (C : MultipletChart Z F) (u v : V) (x y : Spatial) (p q : Bool)
    (hσ : 0 < σ) (n : ℕ) : CoreField J.resolution.smooth :=
  ((Z.fields.smear (C.label p u) (spacetimeBump (shortBump hσ n))).placed physicalUnit x).product
    ((Z.fields.smear (C.label q v) (spacetimeBump (shortBump hσ n))).placed physicalUnit y)

theorem sample_tag (u v : V) (p q : Bool) (hσ : 0 < σ) (hs : 6*(σ+b.rOut) < ‖y-x‖) :
    Sampled (tagged C u v x y p q hσ)
      (J.atPair physicalUnit x y (Z.pointSlice (C.label p u) physicalUnit)
        (Z.pointSlice (C.label q v) physicalUnit)) := by
  have h := pair_samples (Z.pointApprox (C.label p u) physicalUnit hσ)
    (Z.pointApprox (C.label q v) physicalUnit hσ) hs
  simpa only [tagged,ContinuumSector.pointApprox,physicalUnit,inv_one,one_mul] using h

def together (C : MultipletChart Z F) (u v : V) (x y : Spatial) (hσ : 0 < σ) (n : ℕ) :
    CoreField J.resolution.smooth :=
  let A := fun p q => tagged C u v x y p q hσ n
  ((A false false).plus (A false true)).plus ((A true false).plus (A true true))

theorem sample_together (u v : V) (r : ℝ) (hσ : 0 < σ)
    (hs : 6*(σ+b.rOut) < ‖r • y - r • x‖) :
    Sampled (together C u v (r • x) (r • y) hσ) (C.linePair physicalUnit x y u v r) := by
  have h (p q : Bool) := (Z.pointApprox (C.label p u) physicalUnit hσ).summable
    (Z.pointApprox (C.label q v) physicalUnit hσ) hs
  have f := (h false false).add_right (h false true)
  have g := (h true false).add_right (h true true)
  have w (p q : Bool) := sample_tag C u v p q hσ hs
  change Sampled _ (pairSlice J physicalUnit (C.site physicalUnit (r • x) u)
    (C.site physicalUnit (r • y) v))
  rw [C.site_parts,C.site_parts,(f.1.add_left g.1).2,f.2,g.2]
  exact ((w false false).plus (w false true)).plus ((w true false).plus (w true true))

theorem spaced_family (hne : x ≠ y) :
    ∃ (σ : ℝ) (_ : 0 < σ) (φ : ContDiffBump (0:ℝ)), 6*(σ+φ.rOut) < ‖y-x‖ := by
  let s := ‖y-x‖/16
  have ht := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
  have hs : 0 < s := by unfold s; positivity
  let φ : ContDiffBump (0:ℝ) := ⟨s/2,s,by positivity,by linarith⟩
  refine ⟨s,hs,φ,?_⟩
  change 6*(s+s) < _
  unfold s
  linarith

#print axioms XuGap.EnergyPair.Sampled
#print axioms XuGap.EnergyPair.Sampled.plus
#print axioms XuGap.EnergyPair.pair_samples
#print axioms XuGap.EnergyPair.tagged
#print axioms XuGap.EnergyPair.sample_tag
#print axioms XuGap.EnergyPair.together
#print axioms XuGap.EnergyPair.sample_together
#print axioms XuGap.EnergyPair.spaced_family

end XuGap.EnergyPair
