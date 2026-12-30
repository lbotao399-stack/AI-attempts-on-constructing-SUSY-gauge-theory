import SeaRoots.Transport
import SeaRoots.Split

/-! Finite superpositions at one root. The same label may occur with multiple spin components, endpoints, reversals and complex coefficients. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRoots

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows
variable {n : ℕ} [NeZero n]

variable {ι : Type*} {k : Label n}

theorem scaled {f : Config n → Row n} (z : ℂ) (h : Rooted k f) : Rooted k (z • f) := by
  intro t U
  simp only [Pi.smul_apply,h t U,pull_scale]
  rw [smul_comm]

theorem same_root (I : Finset ι) {f : ι → Config n → Row n}
    (h : ∀ i ∈ I, Rooted k (f i)) : Rooted k (∑ i ∈ I, f i) := by
  intro t U
  induction I using Finset.induction_on with
  | empty => simp [pull]
  | @insert a J ha ih =>
    rw [Finset.sum_insert ha,Pi.add_apply,Pi.add_apply,pull_add,smul_add,
      h a (Finset.mem_insert_self _ _) t U,ih (fun i hi => h i (Finset.mem_insert_of_mem hi))]

structure Route (x : Site n) where
  stop : Site n
  spin : Fin 4
  path : Walk x stop

def ray (k : Label n) (p : Route k.1) : Config n → Row n :=
  segment p.path p.spin k.2

theorem ray_cont (p : Route k.1) : Continuous (ray k p) :=
  segment_cont p.path p.spin _

theorem ray_root (p : Route k.1) : Rooted k (ray k p) :=
  segment_root p.path p.spin _

def packet (k : Label n) (I : Finset ι) (z : ι → ℂ) (p : ι → Route k.1) : Config n → Row n :=
  ∑ i ∈ I, z i • ray k (p i)

theorem packet_cont (I : Finset ι) (z : ι → ℂ) (p : ι → Route k.1) :
    Continuous (packet k I z p) := by
  have e : packet k I z p = fun U => ∑ i ∈ I, z i • ray k (p i) U := by
    ext1 U
    rw [packet,Finset.sum_apply]
    rfl
  rw [e]
  exact continuous_finset_sum I (fun i _ => continuous_const.smul (ray_cont (k:=k) (p i)))

theorem packet_root (I : Finset ι) (z : ι → ℂ) (p : ι → Route k.1) :
    Rooted k (packet k I z p) :=
  same_root I (fun i _ => scaled (z i) (ray_root (k:=k) (p i)))

#print axioms XuGap.SeaRoots.scaled
#print axioms XuGap.SeaRoots.same_root
#print axioms XuGap.SeaRoots.Route
#print axioms XuGap.SeaRoots.ray
#print axioms XuGap.SeaRoots.ray_cont
#print axioms XuGap.SeaRoots.ray_root
#print axioms XuGap.SeaRoots.packet
#print axioms XuGap.SeaRoots.packet_cont
#print axioms XuGap.SeaRoots.packet_root

end XuGap.SeaRoots
