import Recovered.ProductLaw

/-! Signed extension with the original bilinear raw source, using the half-columns of MeshSigned. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open MeasureTheory Filter Topology
open XuGap.MagneticMixedDerivatives947 (MagCoord)
variable {S : MagneticScales} {L : Micro S} {F : Boxes S} {I : ℕ → ℕ}
variable {f g : MagCoord → ℝ} {h w : C(PairBox,ℝ)} {k l : ℕ}
variable {R : ℕ → ℝ} {z₀ : SectorLimits F I}
variable {P : ∀ k, 0 < R k} (Z : ShellSelection P z₀)
open Metric
open scoped Classical
variable {D : Filter (ℕ × ℕ)} {x y z : MagCoord × MagCoord}
variable {m : ℕ} {p : PatchChoice}
open XuGap.MagneticFock947
open Finset
variable (A B : PositivePair)

variable (H : Holding z₀)

variable (p : PatchChoice) (sep : tsupport f ×ˢ tsupport g ⊆ offPeriods)
include H sep


theorem fixed_raw (cf : Continuous f) (cg : Continuous g) (pf : isPeriodic f)
    (pg : isPeriodic g) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    Tendsto (fun t => MagneticGrid.rawRead (z₀.stage t) (rawMass (z₀.stage t) f) (rawMass (z₀.stage t) g))
      inOrder (𝓝 (↑(amplitude Z p * (profileMass S f * profileMass S g)):ℂ)) := by
  let A : PositivePair := ⟨f,g,cf,cg,pf,pg,hf,hg,sep⟩
  apply (fixed_positive Z A H p).congr
  intro t
  exact normalized_mass (z₀.stage t) (fixed_even _ _ _) f g

theorem fixed_second (cf : Continuous f) (cg : Continuous g) (pf : isPeriodic f)
    (pg : isPeriodic g) (hf : ∀ x, 0 ≤ f x) :
    Tendsto (fun t => MagneticGrid.rawRead (z₀.stage t) (rawMass (z₀.stage t) f) (rawMass (z₀.stage t) g))
      inOrder (𝓝 (↑(amplitude Z p * (profileMass S f * profileMass S g)):ℂ)) := by
  have ha : isPeriodic (-g) := fun x y => congrArg Neg.neg (pg x y)
  have d₁ : tsupport f ×ˢ tsupport (halfProbe g) ⊆ offPeriods :=
    fun _ h => sep ⟨h.1,(half_support g).1 h.2⟩
  have d₂ : tsupport f ×ˢ tsupport (halfProbe (-g)) ⊆ offPeriods :=
    fun _ h => sep ⟨h.1,(half_support g).2 h.2⟩
  have u := fixed_raw Z H p d₁ cf (half_cont cg) pf (half_periodic pg) hf (fun _ => le_max_right _ _)
  have q := fixed_raw Z H p d₂ cf (half_cont cg.neg) pf (half_periodic ha) hf (fun _ => le_max_right _ _)
  rw [half_mass S cg,mul_sub,mul_sub,Complex.ofReal_sub]
  apply (u.sub q).congr'
  filter_upwards with t
  rw [half_column _ g,_root_.map_sub (MagneticGrid.rawRead (z₀.stage t) (rawMass (z₀.stage t) f))]

theorem fixed_signed (cf : Continuous f) (cg : Continuous g) (pf : isPeriodic f)
    (pg : isPeriodic g) :
    Tendsto (fun t => MagneticGrid.rawRead (z₀.stage t) (rawMass (z₀.stage t) f) (rawMass (z₀.stage t) g))
      inOrder (𝓝 (↑(amplitude Z p * (profileMass S f * profileMass S g)):ℂ)) := by
  have ha : isPeriodic (-f) := fun x y => congrArg Neg.neg (pf x y)
  have d₁ : tsupport (halfProbe f) ×ˢ tsupport g ⊆ offPeriods :=
    fun _ h => sep ⟨(half_support f).1 h.1,h.2⟩
  have d₂ : tsupport (halfProbe (-f)) ×ˢ tsupport g ⊆ offPeriods :=
    fun _ h => sep ⟨(half_support f).2 h.1,h.2⟩
  have u := fixed_second Z H p d₁ (half_cont cf) cg (half_periodic pf) pg (fun _ => le_max_right _ _)
  have q := fixed_second Z H p d₂ (half_cont cf.neg) cg (half_periodic ha) pg (fun _ => le_max_right _ _)
  rw [half_mass S cf,sub_mul,mul_sub,Complex.ofReal_sub]
  apply (u.sub q).congr'
  filter_upwards with t
  rw [half_column _ f,_root_.map_sub (MagneticGrid.rawRead (z₀.stage t)),LinearMap.sub_apply]

#print axioms XuGap.MagneticGrid.Recovered.fixed_raw
#print axioms XuGap.MagneticGrid.Recovered.fixed_second
#print axioms XuGap.MagneticGrid.Recovered.fixed_signed

end XuGap.MagneticGrid.Recovered
end
