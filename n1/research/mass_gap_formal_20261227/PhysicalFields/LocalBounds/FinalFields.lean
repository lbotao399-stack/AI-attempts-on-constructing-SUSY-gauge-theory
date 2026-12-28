import LocalBounds.FinalInput
import LocalBounds.A2Gap

/-!
# Raw weak identities at finite energies suffice for the regular fields

The same truncation acts on the two arguments of every form. The sum
over the derivative index is taken before the divergence limit.
-/
noncomputable section
open MeasureTheory Set Topology Filter Asymptotics
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
open UniformGradient Compose Displace.Terms
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 4500

local notation "lo" => 𝓝[>] (0:ℝ)

open Continuum (Sector Motion Ops Generators Charges)
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Continuum.Sector D} {m : Continuum.Motion s}
    {g : Continuum.Generators m} {φ : Continuum.Grading s} {e : ℝ}

open Continuum (PointFamily Fields Currents hookTests Packet)
variable {Λ : Type*} {F : PointFamily m Λ} {q : Charges g F.grade}
    {loc : F.Local g q.positive hookTests}

theorem Compose.truncation_charge (q : Charges g φ) (z w : ℂ)
    {n : ℕ} (hn : 0 < n) (x : D) :
    s.trunc n (D3.realCharge q.physical z w x) = D3.realCharge q.physical z w (s.trunc n x) := by
  have he := Nat.cast_nonneg (α := ℝ) n
  let P : Module.End ℂ D := (s.cut.core he).comp D.subtype
  have q0 (i : Fin 2) : Commute P (q.physical.Q i) := by
    apply LinearMap.ext
    intro y
    apply Subtype.ext
    change s.P n (q.physical.Q i y : H) = q.physical.cutQ q.cut he i y
    apply ext_inner_right ℂ
    intro u
    rw [s.cut.hermitian n he,← ContinuousLinearMap.adjoint_inner_right
      (q.physical.cutQ q.cut he i),q.physical.cut_adjoint q.cut he i]
    exact q.physical.adj i y (s.cut.core he u)
  have q1 (i : Fin 2) : Commute P (q.physical.bar i) := by
    apply LinearMap.ext
    intro y
    apply Subtype.ext
    change s.P n (q.physical.bar i y : H) = q.physical.cutBar q.cut he i y
    apply ext_inner_left ℂ
    intro u
    rw [← s.cut.hermitian n he,← q.physical.cut_adjoint q.cut he i,
      ContinuousLinearMap.adjoint_inner_right]
    exact (q.physical.adj i (s.cut.core he u) y).symm
  have a : Commute P (D3.realCharge q.physical z w) :=
    ((q0 0).smul_right z |>.add_right ((q0 1).smul_right w)).add_right
      (((q1 0).smul_right (conj z)).add_right ((q1 1).smul_right (conj w)))
  rw [s.trunc_cut hn,s.trunc_cut hn]
  exact DFunLike.congr_fun a.eq x

theorem Compose.truncation_momentum (g : Generators m) (i : Fin 4)
    {n : ℕ} (hn : 0 < n) (x : D) :
    s.trunc n ((g.π i).act x) = (g.π i).act (s.trunc n x) := by
  rw [s.trunc_cut hn,s.trunc_cut hn]
  exact Subtype.ext (g.reduce n (by exact_mod_cast hn) i x)

def Compose.rawVariations (F : PointFamily m Λ) (q : Charges g F.grade) : Prop :=
  ∀ a z w, ∃ b, ∀ u v : D,
    (F.point b).form u v =
      (F.point a).form (D3.realCharge q.physical z w u) v -
        Continuum.sign (F.parity a) * (F.point a).form u (D3.realCharge q.physical z w v)

theorem Compose.point_variations (h : rawVariations F q) :
    (F.build g q.positive hookTests loc).PointVariations q := by
  intro a z w
  obtain ⟨b,hb⟩ := h a z w
  refine ⟨b,?_⟩
  intro u v
  refine tendsto_nhds_unique ((F.point b).partial_limit u v)
    ((((F.point a).partial_limit (D3.realCharge q.physical z w u) v).sub
      (((F.point a).partial_limit u (D3.realCharge q.physical z w v)).const_mul
        (Continuum.sign (F.parity a)))).congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [truncation_charge q z w hn,hb]

def Compose.rawDivergence (F : PointFamily m Λ) (g : Generators m)
    (labels : Fin 4 → Fin 4 → Λ) : Prop :=
  ∀ j (u v : D), (∑ i : Fin 4, (Hook.sg i : ℂ) *
    ((F.point (labels j i)).form ((g.π i).act u) v -
      (F.point (labels j i)).form u ((g.π i).act v))) = 0

theorem Compose.point_divergence (C : Currents (F.build g q.positive hookTests loc))
    (h : rawDivergence F g C.stress) : C.Divergence g := by
  intro j u v
  have ht (i : Fin 4) :=
    ((((F.point (C.stress j i)).partial_limit ((g.π i).act u) v).sub
      ((F.point (C.stress j i)).partial_limit u ((g.π i).act v))).const_mul (Hook.sg i : ℂ))
  refine tendsto_nhds_unique (tendsto_finset_sum Finset.univ (fun i _ => ht i))
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [truncation_momentum g _ hn]
  exact (h j _ _).symm

theorem Compose.point_laws (C : Currents (F.build g q.positive hookTests loc))
    (cons : rawDivergence F g C.stress)
    (cyclic : (F.build g q.positive hookTests loc).HilbertCyclic)
    (ward : rawVariations F q) :
    let Ψ := F.build g q.positive hookTests loc
    Hook.Conserved C.T ∧ Ψ.EnergyCyclic ∧ strong_local Ψ ∧ local_variation Ψ q := by
  let Ψ := F.build g q.positive hookTests loc
  refine ⟨C.conserved g (point_divergence (q := q) (loc := loc) C cons),Ψ.energy_cyclic g q.positive cyclic,
    Ψ.strong_local (F.graphs g q.positive hookTests loc),variation_of_single Ψ q ?_⟩
  intro x r _ a f hf z w
  exact Ψ.super_local q (point_variations (q := q) (loc := loc) ward) (diamond x r) a f hf z w

#print axioms XuGap.Compose.truncation_charge
#print axioms XuGap.Compose.truncation_momentum
#print axioms XuGap.Compose.point_variations
#print axioms XuGap.Compose.point_divergence
#print axioms XuGap.Compose.point_laws
end XuGap
