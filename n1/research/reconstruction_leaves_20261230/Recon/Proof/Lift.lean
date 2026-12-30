import Recon.Stmt.Central
import Recon.Proof.Slab

noncomputable section
/-! The lift of a central projection to an operator on the whole space: nodes `LiftExists` and `LiftLaws`. -/
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology
open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors
namespace Recon.Cen.Lift
variable {T : Theory}

theorem flip {A A' : Module.End ℂ T.U.smooth} (h : ∀ v w : T.U.smooth, ⟪(w : T.H), (A v : T.H)⟫_ℂ = ⟪(A' w : T.H), (v : T.H)⟫_ℂ)
    (v w : T.U.smooth) : ⟪(A w : T.H), (v : T.H)⟫_ℂ = ⟪(w : T.H), (A' v : T.H)⟫_ℂ := by
  have := congrArg conj (h w v)
  rwa [inner_conj_symm, inner_conj_symm] at this

/-- `‖A p Ω‖ ≤ ‖A Ω‖`, by Cauchy and Schwarz only. -/
theorem key (hF : Fields T) (hA : AlgFacts T) {p : T.H →L[ℂ] T.H} (hp : Central0 T p) (w : T.U.smooth) (hw : (w : T.H) = p T.Ω)
    {A : Module.End ℂ T.U.smooth} (mA : A ∈ Alg T) : ‖(A w : T.H)‖ ≤ ‖(A T.Ω : T.H)‖ := by
  obtain ⟨A', mA', h⟩ := hA.adj A mA
  have mB : A' * A ∈ Alg T := mul_mem mA' mA
  have fw : (w : T.H) ∈ Fix T.U := hw ▸ hp.mem _
  have ppw : (w : T.H) = p w := by rw [hw, hp.idem]
  have c1 : ⟪(w : T.H), ((A' * A) w : T.H)⟫_ℂ = ⟪(w : T.H), ((A' * A) T.Ω : T.H)⟫_ℂ := hp.comm _ mB T.Ω w w w hF.vacuum_trans fw hw ppw
  have c2 : ⟪(T.Ω : T.H), ((A' * A) w : T.H)⟫_ℂ = ⟪(w : T.H), ((A' * A) T.Ω : T.H)⟫_ℂ :=
    hp.comm _ mB T.Ω T.Ω w w hF.vacuum_trans hF.vacuum_trans hw hw
  have e : ⟪(A w : T.H), (A w : T.H)⟫_ℂ = ⟪(A T.Ω : T.H), (A w : T.H)⟫_ℂ := by
    rw [flip h, flip h]; exact c1.trans c2.symm
  have a : ‖(A w : T.H)‖ * ‖(A w : T.H)‖ ≤ ‖(A T.Ω : T.H)‖ * ‖(A w : T.H)‖ := by
    calc _ = ‖⟪(A w : T.H), (A w : T.H)⟫_ℂ‖ := by rw [inner_self_eq_norm_sq_to_K]; simp [pow_two]
      _ ≤ _ := by rw [e]; exact norm_inner_le_norm _ _
  rcases (norm_nonneg (A w : T.H)).eq_or_lt with z | z
  · rw [← z]; exact norm_nonneg _
  · exact le_of_mul_le_mul_right a z

/-- The value at `u` of a formal combination of elements of the algebra. -/
def ev (T : Theory) (u : T.U.smooth) : (Alg T →₀ ℂ) →ₗ[ℂ] T.H := Finsupp.linearCombination ℂ fun A : Alg T => (A.1 u : T.H)

theorem ev_eq (c : Alg T →₀ ℂ) : ∃ A ∈ Alg T, ∀ u : T.U.smooth, ev T u c = (A u : T.H) := by
  induction c using Finsupp.induction_linear with
  | zero => exact ⟨0, zero_mem _, fun u => by simp [ev]⟩
  | add f g hf hg =>
    obtain ⟨A, mA, hA⟩ := hf
    obtain ⟨B, mB, hB⟩ := hg
    exact ⟨A + B, add_mem mA mB, fun u => by rw [map_add, hA, hB]; rfl⟩
  | single A z => exact ⟨z • A.1, Subalgebra.smul_mem _ A.2 z, fun u => by simp [ev]⟩

theorem extend (u w : T.U.smooth) (B : ℕ → Module.End ℂ T.U.smooth) (mB : ∀ n, B n ∈ Alg T)
    (dB : DenseRange fun n => (B n u : T.H)) (h : ∀ A ∈ Alg T, ‖(A w : T.H)‖ ≤ ‖(A u : T.H)‖) :
    ∃ Z : T.H →L[ℂ] T.H, (∀ A ∈ Alg T, Z (A u) = A w) ∧ ∀ v, ‖Z v‖ ≤ ‖v‖ := by
  have s (A : Alg T) (u : T.U.smooth) : ev T u (Finsupp.single A 1) = (A.1 u : T.H) := by simp [ev]
  have d : Dense (LinearMap.range (ev T u) : Set T.H) := by
    refine Dense.mono ?_ dB
    rintro _ ⟨n, rfl⟩
    exact ⟨Finsupp.single ⟨B n, mB n⟩ 1, s ⟨B n, mB n⟩ u⟩
  have e (c) : ‖ev T w c‖ ≤ 1 * ‖ev T u c‖ := by
    obtain ⟨A, mA, hA⟩ := ev_eq c
    rw [hA, hA, one_mul]; exact h A mA
  obtain ⟨Z, h1, h2⟩ := exists_extend (ev T u) d (ev T w) zero_le_one e
  refine ⟨Z, fun A mA => ?_, fun v => ?_⟩
  · have := h1 (Finsupp.single ⟨A, mA⟩ 1)
    rwa [s, s] at this
  · have := Z.le_of_opNorm_le h2 v
    rwa [one_mul] at this

theorem liftExists : LiftExists := by
  intro T _ hF hA p hp
  obtain ⟨B, mB, dB⟩ := hA.countable
  let w : T.U.smooth := ⟨p T.Ω, fixed_smooth (hp.mem _)⟩
  obtain ⟨Z, h1, h2⟩ := extend T.Ω w B mB dB fun A mA => key hF hA hp w rfl mA
  refine ⟨Z, fun A mA u hu => ?_, h2⟩
  have : u = w := Subtype.ext hu
  rw [this]; exact h1 A mA

theorem field_mem {V : T.L} {h : Test} (hh : HasCompactSupport h) : T.field V h ∈ Alg T := Algebra.subset_adjoin ⟨V, h, hh, rfl⟩

theorem liftLaws : LiftLaws := by
  intro T _ hF hA p Z hp hZ
  obtain ⟨B, mB, dB⟩ := hA.countable
  let w : T.U.smooth := ⟨p T.Ω, fixed_smooth (hp.mem _)⟩
  have Zw {A} (mA : A ∈ Alg T) : Z (A T.Ω) = A w := hZ A mA w rfl
  have ext2 {f g : T.H → T.H} (cf : Continuous f) (cg : Continuous g) (h : ∀ A ∈ Alg T, f (A T.Ω) = g (A T.Ω)) (v) : f v = g v :=
    congrFun (Continuous.ext_on dB cf cg (by rintro _ ⟨n, rfl⟩; exact h _ (mB n))) v
  have ext3 {f g : T.H → ℂ} (cf : Continuous f) (cg : Continuous g) (h : ∀ A ∈ Alg T, f (A T.Ω) = g (A T.Ω)) (v) : f v = g v :=
    congrFun (Continuous.ext_on dB cf cg (by rintro _ ⟨n, rfl⟩; exact h _ (mB n))) v
  have ext {x y : T.H} (h : ∀ A ∈ Alg T, ⟪(A T.Ω : T.H), x⟫_ℂ = ⟪(A T.Ω : T.H), y⟫_ℂ) : x = y :=
    ext_inner_left ℂ (ext3 (f := fun v => ⟪v, x⟫_ℂ) (g := fun v => ⟪v, y⟫_ℂ) (by fun_prop) (by fun_prop) h)
  have symm (v u : T.H) : ⟪u, Z v⟫_ℂ = ⟪Z u, v⟫_ℂ := by
    refine ext3 (f := fun v => ⟪u, Z v⟫_ℂ) (g := fun v => ⟪Z u, v⟫_ℂ) (by fun_prop) (by fun_prop) (fun A mA => ?_) v
    refine ext3 (f := fun u => ⟪u, Z (A T.Ω)⟫_ℂ) (g := fun u => ⟪Z u, (A T.Ω : T.H)⟫_ℂ) (by fun_prop) (by fun_prop) (fun C mC => ?_) u
    obtain ⟨C', mC', h⟩ := hA.adj C mC
    simp only [Zw mA, Zw mC]
    rw [flip h, flip h]
    exact hp.comm (C' * A) (mul_mem mC' mA) T.Ω T.Ω w w hF.vacuum_trans hF.vacuum_trans rfl rfl
  have cpt (V) (h : Test) (hh : HasCompactSupport h) (v u : T.U.smooth) (e : (u : T.H) = Z v) : (T.field V h u : T.H) = Z (T.field V h v) := by
    obtain ⟨F', mF', hF'⟩ := hA.adj _ (field_mem (V := V) hh)
    refine ext fun C mC => ?_
    rw [hF', symm, Zw mC, e, hF']
    change ⟪((F' * C) T.Ω : T.H), _⟫_ℂ = _
    rw [symm, Zw (mul_mem mF' mC)]; rfl
  refine ⟨symm, fun x v => ?_, fun V h v u e => ?_, fun v hv => ?_⟩
  · refine ext2 (f := fun v => Z (T.U.trans x v)) (g := fun v => T.U.trans x (Z v)) (Z.continuous.comp (T.U.trans x).continuous)
      ((T.U.trans x).continuous.comp Z.continuous) (fun A mA => ?_) v
    obtain ⟨C, mC, hC⟩ := hA.trans A mA x
    simp only [hC, Zw mA]
    have a : (⟨T.U.trans x T.Ω, PoincareRep.trans_mem T.Ω.2 x⟩ : T.U.smooth) = T.Ω := Subtype.ext (hF.vacuum_trans x)
    have b : (⟨T.U.trans x w, PoincareRep.trans_mem w.2 x⟩ : T.U.smooth) = w := Subtype.ext (hp.mem _ x)
    rw [a, b, Zw mC]
  · obtain ⟨g, cg, -, tg⟩ := exists_cut h
    have c (u : T.U.smooth) : Tendsto (fun n => (T.field V (g n) u : T.H)) atTop (𝓝 (T.field V h u)) := by
      have := ((field_cont hF V 0 u).tendsto h).comp tg
      simpa [PoincareRep.energy] using this
    exact tendsto_nhds_unique (c u) ((((Z.continuous.tendsto _).comp (c v))).congr fun n => (cpt V (g n) (cg n) v u e).symm)
  · refine ext fun C mC => ?_
    obtain ⟨C', mC', h⟩ := hA.adj C mC
    have f1 : v ∈ T.U.smooth := fixed_smooth hv
    let pv : T.U.smooth := ⟨p v, fixed_smooth (hp.mem _)⟩
    rw [symm, Zw mC]
    have := hp.comm C' mC' ⟨v, f1⟩ T.Ω pv w hv hF.vacuum_trans rfl rfl
    rw [show ⟪(C w : T.H), v⟫_ℂ = _ from flip h ⟨v, f1⟩ w, show ⟪(C T.Ω : T.H), p v⟫_ℂ = _ from flip h pv T.Ω]
    exact this.symm

end Recon.Cen.Lift

namespace Recon.Cen
theorem liftExists : LiftExists := Lift.liftExists
theorem liftLaws : LiftLaws := Lift.liftLaws
example : LiftExists := liftExists
example : LiftLaws := liftLaws
end Recon.Cen
