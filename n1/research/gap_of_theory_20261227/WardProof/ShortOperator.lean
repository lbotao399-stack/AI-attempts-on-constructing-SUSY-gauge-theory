import WardDag.ShortOperator
import WardLib.FormOperator
import GoT.Stmt.PointBlocks
import GoT.Proof.PointBlocks
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology MeasureTheory
namespace GoT

theorem WardProof.ShortOperator (pb : Stmt.PointBlocks) : Ward.ShortOperator := by
  intro T h n m S V hV W hW
  obtain ⟨C, hC⟩ := S.remainder (1 / 2) V hV W hW
  refine ⟨|C|, S.δ, S.r₀ (1 / 2), S.weight, S.δ_pos, S.r₀_pos _, ?_⟩
  rintro s s0 sr w w1 w0 Pr ⟨f, g, hf, hg, lim⟩
  obtain ⟨e, he⟩ := exists_shrinks 0
  set X := (s / 2) • w with hX
  have nX : ‖X‖ = s / 2 := by rw [hX, norm_smul, w1, mul_one, Real.norm_of_nonneg (by positivity)]
  have dX : dist X (-X) = s := by
    rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ X, norm_smul, nX]; norm_num; ring
  have sh : (X, -X) ∈ Theory.Shape (1 / 2) (S.r₀ (1 / 2)) := by
    refine ⟨fun q => ?_, by rw [dX]; exact sr, ?_, ?_⟩
    · have : dist X (-X) = 0 := by rw [← (show X = -X from q), dist_self]
      linarith
    · rw [dX, nX]; linarith
    · change ‖-X‖ ≤ _ * dist X (-X); rw [norm_neg, dX, nX]; linarith
  have X0 : X 0 = 0 := by simp [hX, w0]
  have bd := hC X (-X) sh X0 (by simp [X0]) f g e hf hg he
  rw [dX] at bd
  let D : Submodule ℂ T.U.smooth :=
    { carrier := {x | ∃ E, 0 ≤ E ∧ (x : T.H) ∈ T.U.low E}
      zero_mem' := ⟨0, le_rfl, Submodule.zero_mem _⟩
      add_mem' := fun {x y} ⟨a, a0, ha⟩ ⟨b, b0, hb⟩ => ⟨max a b, a0.trans (le_max_left _ _),
        Submodule.add_mem _ (Point.low_mono T.U (le_max_left _ _) ha) (Point.low_mono T.U (le_max_right _ _) hb)⟩
      smul_mem' := fun c x ⟨a, a0, ha⟩ => ⟨a, a0, Submodule.smul_mem _ c ha⟩ }
  let Z := S.dAt V W s w
  let L (j : ℕ) : D →ₗ⋆[ℂ] D →ₗ[ℂ] ℂ := LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
    (fun x y => ⟪((x : T.U.smooth) : T.H), (T.field V (f j) (T.field W (g j) y) - S.cAt V W s w • (y : T.U.smooth)
      - T.field Z (e j) y : T.U.smooth)⟫_ℂ)
    (fun _ _ _ => by simp [inner_add_left]; ring) (fun _ _ _ => by simp [inner_smul_left]; ring)
    (fun x y y' => by
      rw [← inner_add_right]
      refine congrArg (fun z : T.H => ⟪((x : T.U.smooth) : T.H), z⟫_ℂ) ?_
      simp only [Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul, map_add, smul_add]; abel)
    (fun c x y => by simp [inner_smul_right, inner_sub_right]; ring)
  have lz (E : ℝ) (hE : 0 ≤ E) (x y : T.U.smooth) (hx : (x : T.H) ∈ T.U.low E) (hy : (y : T.H) ∈ T.U.low E) :
      Tendsto (fun j => ⟪(x : T.H), (T.field Z (e j) y : T.H)⟫_ℂ) atTop (𝓝 ⟪(x : T.H), T.block E Z y⟫_ℂ) := by
    have b := ((pb T h).1 Z E hE).1.2
    simp only [b _ y x hy hx]
    have := shrink_lim he (PointBlocks.el_cont (T.block E Z) (x : T.H) (y : T.H))
    rwa [PointBlocks.el_zero] at this
  have ex (x y : D) : ∃ E, 0 ≤ E ∧ ((x : T.U.smooth) : T.H) ∈ T.U.low E ∧ ((y : T.U.smooth) : T.H) ∈ T.U.low E := by
    obtain ⟨⟨x, a, a0, ha⟩, ⟨y, b, b0, hb⟩⟩ := x, y
    exact ⟨max a b, a0.trans (le_max_left _ _), Point.low_mono T.U (le_max_left _ _) ha,
      Point.low_mono T.U (le_max_right _ _) hb⟩
  have ll (E : ℝ) (hE : 0 ≤ E) (x y : D) (hx : ((x : T.U.smooth) : T.H) ∈ T.U.low E)
      (hy : ((y : T.U.smooth) : T.H) ∈ T.U.low E) : Tendsto (fun j => L j x y) atTop
      (𝓝 (Pr x y - S.cAt V W s w * ⟪((x : T.U.smooth) : T.H), ((y : T.U.smooth) : T.H)⟫_ℂ -
        ⟪((x : T.U.smooth) : T.H), T.block E Z (y : T.U.smooth)⟫_ℂ)) := by
    refine (((lim E hE x y hx hy).sub_const _).sub (lz E hE x y hx hy)).congr fun j => ?_
    change _ = ⟪((x : T.U.smooth) : T.H), (T.field V (f j) (T.field W (g j) y) - S.cAt V W s w • (y : T.U.smooth)
      - T.field Z (e j) y : T.U.smooth)⟫_ℂ
    simp only [Submodule.coe_sub, Submodule.coe_smul, inner_sub_right, inner_smul_right]
  choose En E0 e1 e2 using ex
  obtain ⟨R, Rn, hR⟩ := WardLib.limit_op (T.U.smooth.subtype ∘ₗ T.U.energy S.weight ∘ₗ D.subtype) L _
    (M := |C| * s ^ S.δ) (by positivity) (fun x y => ll _ (E0 x y) x y (e1 x y) (e2 x y))
    (fun x y t ht => (bd y x t ht).mono fun j hj => hj.trans (by
      change _ ≤ |C| * s ^ S.δ * ‖(T.U.energy S.weight x : T.H)‖ * ‖(T.U.energy S.weight y : T.H)‖ + t
      gcongr; exact le_abs_self C))
  refine ⟨R, Rn, fun E hE x y hx hy => ?_⟩
  let x' : D := ⟨x, E, hE, hx⟩
  let y' : D := ⟨y, E, hE, hy⟩
  have q := tendsto_nhds_unique (ll _ (E0 x' y') x' y' (e1 x' y') (e2 x' y')) (ll E hE x' y' hx hy)
  have q' := q.symm.trans (hR x' y')
  change Pr x y - S.cAt V W s w * ⟪(x : T.H), (y : T.H)⟫_ℂ - ⟪(x : T.H), T.block E Z y⟫_ℂ =
    ⟪(T.U.energy S.weight x : T.H), R (T.U.energy S.weight y : T.H)⟫_ℂ at q'
  rw [← q']; ring

end GoT
