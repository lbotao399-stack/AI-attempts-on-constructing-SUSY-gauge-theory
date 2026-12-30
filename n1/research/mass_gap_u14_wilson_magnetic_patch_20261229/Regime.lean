import WilsonPatch.Flat
import WilsonPatch.GaugeLaw

/-!
# A single reference and absolute threshold before choosing either regulator exponent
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

variable {n : ℕ} [NeZero n] {A : Config n} {β : ℝ}

structure Reference where
  p : PatchChoice
  c : CollarConstant
  D : ℝ
  pos : 0 < D
  control : ∀ (n : ℕ) [NeZero n] (A : Config n),
    A ∈ patch (reference p.s.ε n) ((n:ℝ)⁻¹^4) → controlled D A

theorem reference_exists : Nonempty Reference := by
  obtain ⟨p⟩ := patch_choice
  obtain ⟨c⟩ := constant_exists
  obtain ⟨D,h,t⟩ := patch_bound p.s.ε
  exact ⟨⟨p,c,D,h,t⟩⟩

structure Ready (r : Reference) (n : ℕ) : Prop where
  even : Even n
  start : ready r.p.s (fineCost*r.p.D) n (3^r.p.j)
  flat : flatReady n
  twist : fineEnough r.c r.D n
  unit : fineEnough r.c 4 n

variable (r : Reference)

theorem threshold : ∃ L : ℕ, ∀ i l : ℕ, L ≤ l → Ready r (32*3^i*3^l) := by
  obtain ⟨L,g⟩ := original_sizes r.p.s (fineCost*r.p.D) r.p.j r.p.probes
  obtain ⟨M,b⟩ := flat_after
  obtain ⟨N,u⟩ := late r.c r.D
  obtain ⟨P,v⟩ := late r.c 4
  obtain ⟨a,h⟩ := pow_unbounded_of_one_lt (M+N+P) (by decide : 1<(3:ℕ))
  refine ⟨max L a,fun i l hl => ?_⟩
  have d : 3^a ≤ (3:ℕ)^l := Nat.pow_le_pow_right (by decide) (by omega)
  have t : M+N+P ≤ 32*3^i*3^l := h.le.trans
    (d.trans (Nat.le_mul_of_pos_left _ (by positivity)))
  have z : Even (32*3^i*3^l) := by
    exact ⟨16*3^i*3^l,by ring⟩
  exact ⟨z,g i l (by omega),b _ (by omega),u _ (by omega),v _ (by omega)⟩

def pool (r : Reference) (n : ℕ) [NeZero n] :=
  patch (reference r.p.s.ε n) ((n:ℝ)⁻¹^4)

def volume (n : ℕ) := ((1/5832:ℝ)*(n:ℝ)⁻¹^12)^(4*n^4)

theorem volume_pos (n : ℕ) [NeZero n] : 0 < volume n := by
  have p := NeZero.pos n
  unfold volume
  positivity

theorem volume_le (V : Config n) :
    volume n ≤ (linkMeasure n).real (patch V ((n:ℝ)⁻¹^4)) := by
  have card : Fintype.card (Link n) = 4*n^4 := by
    simp [Link,Site]
    ring
  rw [patch_mass,volume,←card,←Finset.card_univ,←Finset.prod_const]
  exact Finset.prod_le_prod (fun _ _ => by positivity) fun i _ => chord_haar n (NeZero.pos n) (V i)

theorem inside_flat (q : A ∈ patch 1 ((n:ℝ)⁻¹^4)) : A ∈ patch 1 ((n:ℝ)⁻¹^2) := by
  have h := (patch_mem A _ _).mp q
  exact (patch_mem A _ _).mpr fun i => (h i).trans_le
    (pow_le_pow_of_le_one (mesh_range n).1 (mesh_range n).2 (by decide))

theorem gauge_on_pool (h : 0 ≤ β) (a : Ready r n) (q : A ∈ pool r n) :
    baseFloor r.c β r.D n ≤ twistedGauge β A ∧ twistedGauge β A ≠ 0 := by
  have d := r.control n A q
  exact ⟨density_lower r.c h a.twist d,positive r.c h a.twist d⟩

theorem gauge_on_flat (h : 0 ≤ β) (a : Ready r n) (q : A ∈ patch 1 ((n:ℝ)⁻¹^2)) :
    baseFloor r.c β 4 n ≤ twistedGauge β A ∧ twistedGauge β A ≠ 0 := by
  have d : controlled 4 A := fun x i j _ => flat_plaquette q x i j
  exact ⟨density_lower r.c h a.unit d,positive r.c h a.unit d⟩

theorem simultaneous (W : ℝ) :
    ∃ L : ℕ, ∀ i l : ℕ, L ≤ l → ∀ (n : ℕ) [NeZero n], n = 32*3^i*3^l →
      Ready r n ∧ volume n ≤ (linkMeasure n).real (pool r n) ∧
        ∀ A ∈ pool r n, Index r.p A ∧
        ∀ k, ∀ G : Matrix (FullIndex n) (FullIndex n) ℂ, Stationary G W →
          Witness r.p.s r.p.c k (3^r.p.j) A G (terminalGraph k A G) := by
  obtain ⟨L,a⟩ := threshold r
  obtain ⟨M,b⟩ := extra_delay r.p W 0
  refine ⟨max L M,?_⟩
  intro i l hl n _ e
  have v : Ready r n := e.symm ▸ a i l (by omega)
  have w : r.p.late W 0 n := e.symm ▸ b i l (by omega)
  refine ⟨v,volume_le _,fun A q => ?_⟩
  have h := (gauge_on_pool r (le_refl (0:ℝ)) v q).2
  exact ⟨fine_index h v.start q,fun k _ t => chosen_graph w q k t⟩

#print axioms XuGap.MagneticGrid.WilsonPatch.Reference
#print axioms XuGap.MagneticGrid.WilsonPatch.reference_exists
#print axioms XuGap.MagneticGrid.WilsonPatch.Ready
#print axioms XuGap.MagneticGrid.WilsonPatch.threshold
#print axioms XuGap.MagneticGrid.WilsonPatch.pool
#print axioms XuGap.MagneticGrid.WilsonPatch.volume
#print axioms XuGap.MagneticGrid.WilsonPatch.volume_pos
#print axioms XuGap.MagneticGrid.WilsonPatch.volume_le
#print axioms XuGap.MagneticGrid.WilsonPatch.inside_flat
#print axioms XuGap.MagneticGrid.WilsonPatch.gauge_on_pool
#print axioms XuGap.MagneticGrid.WilsonPatch.gauge_on_flat
#print axioms XuGap.MagneticGrid.WilsonPatch.simultaneous

end XuGap.MagneticGrid.WilsonPatch
