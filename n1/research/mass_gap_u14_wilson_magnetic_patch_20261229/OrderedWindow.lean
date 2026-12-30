import WilsonPatch.HotWindow
import RawOrder

/-!
# Excision commutes with the original cutoff-first order on moving profiles
-/
noncomputable section
namespace XuGap.MagneticGrid.WilsonPatch
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1550000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 190000
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 (Config Site Link linkMeasure)
open XuGap.ActualNativePhysicalSignMatrix (FullIndex)
variable {S : MagneticScales}
local instance (a : Micro S) : NeZero a.side := ⟨(micro_side a).ne'⟩
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
variable {b : Micro S} {n M : ℕ} [NeZero n] {p : PatchChoice} {K D B β r t : ℝ}
open Real (exp log)



open XuGap.MagneticMixedDerivatives947 (MagCoord)
open XuGap.MagneticFock947
variable {f g : MagCoord → ℝ} {s : Set (Config b.side)}

theorem side_lower (Y : Boxes S) (l j : ℕ) : j < (Y.fixed l j).side := by
  have h : 1 < (3:ℕ)^Y.k := one_lt_pow₀ (by decide : 1 < (3:ℕ)) Y.kpos.ne'
  have u : Y.N j < (3^Y.k)^(Y.N j) := Nat.lt_pow_self h
  exact lt_of_lt_of_le ((Y.deeper.id_le j).trans_lt u)
    (Nat.le_mul_of_pos_left _ S.hn)

theorem sides_grow {ι : Type*} {f : Filter ι} (Y : Boxes S) (l j : ι → ℕ)
    (r : Tendsto j f atTop) :
    Tendsto (fun i => (Y.fixed (l i) (j i)).side) f atTop :=
  tendsto_atTop_mono (fun i => (side_lower Y (l i) (j i)).le) r

theorem through_shell (p : PatchChoice) (B : ℝ) :
    ∃ K : ℝ, ∀ {S : MagneticScales} (Y : Boxes S) (l j : ℕ × ℕ → ℕ)
      (u v : ℕ × ℕ → MagCoord → ℝ),
    Tendsto j inOrder atTop →
    (∀ᶠ i in inOrder, let b := Y.fixed (l i) (j i)
                     b.β ≤ B*(b.side:ℝ)^2 ∧ unitTest (testAt b.side (u i)) ∧
                       unitTest (testAt b.side (v i))) →
    ∀ z : ℂ × ℂ,
      Tendsto (fun i => originalValues p (Y.fixed (l i) (j i)) (u i) (v i)) inOrder (𝓝 z) ↔
      Tendsto (fun i => let b := Y.fixed (l i) (j i)
                        outsideValues p b (u i) (v i) {A | discarded K B b A}) inOrder (𝓝 z) := by
  obtain ⟨K,J,q⟩ := original_window p B
  refine ⟨K,?_⟩
  intro S Y l j u v r h z
  apply same_limit (fun _ => S) (fun i => Y.fixed (l i) (j i)) p u v
    (fun i => {A | discarded K B (Y.fixed (l i) (j i)) A}) (sides_grow Y l j r) _ z
  filter_upwards [h,r.eventually (eventually_ge_atTop J)] with i a d
  exact ⟨q Y (l i) (j i) d a.1,a.2⟩

theorem original_depth (j : ℕ → ℕ) (h : StrictMono j) :
    Tendsto (fun i : ℕ × ℕ => j i.2) inOrder atTop :=
  tendsto_atTop.2 fun N => Filter.eventually_curry_iff.mpr
    (Eventually.of_forall fun _ => h.tendsto_atTop.eventually (eventually_ge_atTop N))

#print axioms XuGap.MagneticGrid.WilsonPatch.side_lower
#print axioms XuGap.MagneticGrid.WilsonPatch.sides_grow
#print axioms XuGap.MagneticGrid.WilsonPatch.through_shell
#print axioms XuGap.MagneticGrid.WilsonPatch.original_depth

end XuGap.MagneticGrid.WilsonPatch
