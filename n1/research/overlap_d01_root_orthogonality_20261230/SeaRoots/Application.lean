import SeaRoots.Color
import SeaRows.Window

/-! Root reduction of the original price and of the absolute sum over heights. Only the signed quadratic input is split, before inserting any bounded spectator. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRoots

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)


variable {ι κ : Type*} {k : ι → Label s.reference.geometry.n}

include hs in
theorem from_roots (I : Finset ι) (hk : Function.Injective k) (z : ι → ℂ)
    {f : ι → Family s} {g : Family s} (hf : ∀ i, Continuous (f i)) (hg : Continuous g)
    (rf : ∀ i, Rooted (k i) (f i)) :
    s.mass * readTV s (∑ i ∈ I, z i • f i) g ^ 2 ≤
      (∑ i ∈ I, ‖z i‖ ^ 2 * budget s (f i)) * second s g := by
  rw [read_eq hs,← price_orthogonal hs I hk z hf rf]
  exact total_sq hs (sum_cont I (f:=fun i => z i • f i) (fun i => scale_cont _ (hf i))) hg

include hs in
theorem packet_price (x : Site s.reference.geometry.n) (a : Fin 3)
    (J : Finset κ) (b : κ → ℂ) (p : κ → Route x) :
    budget s (packet (x,a) J b p) = budget s (packet (x,0) J b p) := by
  rw [← mixed_diag hs (packet_cont (k:=(x,a)) J b p),
    ← mixed_diag hs (packet_cont (k:=(x,0)) J b p),same_color hs x a]

include hs in
theorem measured (I : Finset ι) (hk : Function.Injective k)
    (z : ι → ℂ) (J : ι → Finset κ) (b : ι → κ → ℂ) (p : ∀ i, κ → Route (k i).1)
    {g : Family s} (hg : Continuous g) {H : ℝ} (hH : 0 ≤ H)
    (hG : ∀ U, Active s.reference.beta U s.mass → ‖col (g U)‖ ≤ H) :
    readTV s (∑ i ∈ I, z i • packet (k i) (J i) (b i) (p i)) g ≤
      H * Real.sqrt ((∑ i ∈ I, ‖z i‖ ^ 2 *
        budget s (packet ((k i).1,0) (J i) (b i) (p i))) / s.mass) := by
  let f : ι → Family s := fun i => packet (k i) (J i) (b i) (p i)
  have hf : ∀ i, Continuous (f i) := fun i => packet_cont (k:=k i) (J i) (b i) (p i)
  have e : budget s (∑ i ∈ I, z i • f i) =
      ∑ i ∈ I, ‖z i‖ ^ 2 * budget s (packet ((k i).1,0) (J i) (b i) (p i)) := by
    rw [price_orthogonal hs I hk z hf (fun i => packet_root (k:=k i) (J i) (b i) (p i))]
    exact Finset.sum_congr rfl (fun i _ => congrArg (‖z i‖ ^ 2 * ·)
      (packet_price hs (k i).1 (k i).2 (J i) (b i) (p i)))
  rw [read_eq hs,← e]
  exact total_bound hs (sum_cont I (f:=fun i => z i • f i)
    (fun i => scale_cont _ (hf i))) hg hH hG

#print axioms XuGap.SeaRoots.from_roots
#print axioms XuGap.SeaRoots.packet_price
#print axioms XuGap.SeaRoots.measured

end XuGap.SeaRoots
