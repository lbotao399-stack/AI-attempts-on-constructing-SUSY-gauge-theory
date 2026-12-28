import LocalBounds.SpectralRealization
import LocalBounds.Unique

/-!
# One translation action determines the two sets of spectral data

The only compatibility condition in this direction is equality of
positive-band translations. It implies the full action, all four
unbounded derivatives, the domain condition on every spectral cut,
the physical projections and the physical compressed Hamiltonian.
-/
noncomputable section
open Filter Topology Set MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
open Spectral Compose
open Continuum (Motion Generators Grading Charges)

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 5000

variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [MeasurableSpace X] {ν : Measure X} {S : Model H ν}
    {D : Submodule ℂ H} {s : Continuum.Sector D} {m : Motion s}
    {g : Generators m} {e : Grading s} {d : ℝ}

theorem Compose.full_action (B : Boosts S) (agree : ∀ t, 0 < t → m.tr t = B.tr t)
    (x : Spacetime) : m.U x = S.U (-x) := by
  ext v
  have lim : Tendsto (fun n : ℕ => (B.tr n).R x v) atTop (𝓝 (S.U (-x) v)) := by
    have h := S.exhaust (r := fun n : ℕ => (n : ℝ))
      (fun _ _ h => Nat.cast_le.mpr h) tendsto_natCast_atTop_atTop v
    have t := (((S.T (-Spectral.split x) - 1).continuous.tendsto v).comp h).add_const v
    simpa only [Boosts.tr, Model.U, map_neg, Model.L, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.mul_apply,Function.comp_def,ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.one_apply,sub_add_cancel] using t
  refine tendsto_nhds_unique (((m.U x).continuous.tendsto v).comp (s.exhaust v)) ?_
  have h := strong_product (Q := fun n => s.P n) (fun n => s.cut.contract _ (Nat.cast_nonneg _))
    s.exhaust lim
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [← agree n hn',m.right _ hn']
  rfl

theorem Compose.generated_by (g : Generators m)
    (action : ∀ x, m.U x = S.U (-x)) : S.Generates (fun i => (g.π i).act) := by
  intro i v
  have h := (full_derivative g v 0).hasLineDerivAt (-Hook.e i)
  change HasLineDerivAt ℝ (fun x => m.U x v)
    (m.U 0 (tangent (velocity g v) (-Hook.e i))) 0 (-Hook.e i) at h
  have axis : tangent (velocity g v) (Hook.e i) = velocity g v i := by
    rw [tangent_apply]
    simp [Hook.e,Pi.single_apply,ite_smul]
  rw [m.zero,ContinuousLinearMap.one_apply,map_neg,axis,velocity,neg_smul,neg_neg] at h
  simpa only [HasLineDerivAt,zero_add,action,smul_neg,neg_neg,Hook.e] using h

theorem Compose.chart_core (g : Generators m) (B : Boosts S)
    (action : ∀ x, m.U x = S.U (-x)) (hd : 0 ≤ d) (v : H) : S.P d v ∈ D := by
  have temporal (w : D) : ∀ᵐ a ∂ν, S.W (s.energy w) a = (S.k a).1 * S.W w a := by
    have h := Model.temporal (B.coordinates (generated_by g action)) w
    rw [g.time] at h
    exact h
  have weak (x : H) (hx : S.P d x = x) (w : D) :
      ⟪S.HP d x,(w:H)⟫_ℂ = ⟪x,(s.energy w:H)⟫_ℂ := by
    rw [← S.W.inner_map_map,← S.W.inner_map_map x,L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [S.HP_apply d x,temporal w] with a ha hw
    rw [ha,hx,hw,RCLike.inner_apply,RCLike.inner_apply,map_mul,Complex.conj_ofReal]
    ring
  have h := weak_fixed s hd (S.P d) (S.HP d) (S.HP_bound hd)
    (S.energy_supported d).1 weak (S.P d v) (S.cut.idem _ hd v)
  exact h ▸ s.cut.domain d hd (S.P d v)

theorem Compose.physical_cut (g : Generators m) (B : Boosts S)
    (action : ∀ x, m.U x = S.U (-x)) (hd : 0 ≤ d) : s.P d = S.P d := by
  have r := B.domainCut (generated_by g action) (fun _ he => chart_core g B action he)
  rw [g.time] at r
  exact cut_unique s.cut r hd

theorem Compose.physical_energy (g : Generators m) (B : Boosts S)
    (action : ∀ x, m.U x = S.U (-x)) (hd : 0 < d) : s.HP d = S.HP d := by
  have r := B.domainCut (generated_by g action) (fun _ he => chart_core g B action he)
  ext v
  have h := S.energy r (Model.temporal (B.coordinates (generated_by g action))) d hd v
  have core : s.cut.core hd.le v = r.core hd.le v :=
    Subtype.ext (DFunLike.congr_fun (physical_cut g B action hd.le) v)
  rw [s.HP_apply hd.le,core,h]
  exact congrArg (fun T : Continuum.Ops D => (T.act (r.core hd.le v):H)) g.time.symm


def Compose.spectral_split (B : Boosts S) : D2.Split H :=
  ⟨S.proj origin,S.proj nullPart,S.proj timelike,B.resolve⟩

omit [CompleteSpace H] in
private theorem projection_comm (S : Model H ν) {K : Set Four} (hK : MeasurableSet K)
    (d : ℝ) : Commute (S.proj K) (S.P d) := by
  have hl : MeasurableSet (low d) := measurableSet_le measurable_fst measurable_const
  ext v
  change S.proj K (S.proj (low d) v) = S.proj (low d) (S.proj K v)
  rw [S.inter hK hl,S.inter hl hK,inter_comm]

theorem Compose.joint_spectral (g : Generators m) (B : Boosts S)
    (action : ∀ x, m.U x = S.U (-x)) (hd : 0 ≤ d) :
    Commute (spectral_split B).N (s.P d) ∧ Commute (spectral_split B).O (s.P d) := by
  rw [physical_cut g B action hd]
  exact ⟨projection_comm S meas_null d,projection_comm S meas_origin d⟩

theorem Compose.charge_spectral (q : Charges g e) (B : Boosts S)
    (action : ∀ x, m.U x = S.U (-x)) (hd : 0 ≤ d) (b : Bool) (i : Fin 2) :
    Commute (spectral_split B).O (D2.charge q.physical q.cut b i d) ∧
    Commute (spectral_split B).N (D2.charge q.physical q.cut b i d) := by
  have gen : S.Generates q.physical.P := generated_by g action
  have r := B.domainCut gen (fun _ he => chart_core g B action he)
  have core (v : H) : q.cut.core hd v = r.core hd v :=
    Subtype.ext (DFunLike.congr_fun (physical_cut g B action hd) v)
  have hQ : q.physical.cutQ q.cut hd i = q.physical.cutQ r hd i := by
    ext v
    exact congrArg (fun y => (q.physical.Q i y:H)) (core v)
  have hBar : q.physical.cutBar q.cut hd i = q.physical.cutBar r hd i := by
    ext v
    exact congrArg (fun y => (q.physical.bar i y:H)) (core v)
  have o := B.charges q.physical (B.coordinates gen) r hd i meas_origin
  have n := B.charges q.physical (B.coordinates gen) r hd i meas_null
  rw [D2.charge,dif_pos hd,hQ,hBar]
  cases b
  · exact ⟨o.1,n.1⟩
  · exact ⟨o.2,n.2⟩

#print axioms XuGap.Compose.joint_spectral
#print axioms XuGap.Compose.charge_spectral
#print axioms XuGap.Compose.full_action
#print axioms XuGap.Compose.generated_by
#print axioms XuGap.Compose.chart_core
#print axioms XuGap.Compose.physical_cut
#print axioms XuGap.Compose.physical_energy
end XuGap
