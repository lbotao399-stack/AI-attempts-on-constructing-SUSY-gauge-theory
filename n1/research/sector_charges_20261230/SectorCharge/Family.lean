import SectorCharge.Formal

/-! # Countably many words, closed under the charges and the momentum

`Family`: countably many combinations of words with compactly supported test functions. They are closed under the charges, under the momentum, and under
one more field from a countable set of labels and test functions, and they span a dense space in each energy norm of each sector. -/

noncomputable section

open scoped ComplexConjugate InnerProductSpace Topology
open Filter Complex GoT GoT.Theory LatticeGap LatticeDag.Sectors

namespace SectorCharge

structure Family (T : Theory) where
  A : Set (Combo T)
  B : Set T.L
  t : Set Test
  countable : A.Countable
  cpt : A ⊆ cpt T
  one : one T ∈ A
  dc : ∀ α, ∀ X ∈ A, dc α X ∈ A
  db : ∀ α, ∀ X ∈ A, db α X ∈ A
  dp : ∀ μ, ∀ X ∈ A, dp μ X ∈ A
  op : ∀ b ∈ B, ∀ f ∈ t, ∀ X ∈ A, op b f X ∈ A
  span : Submodule.span ℂ B = ⊤
  dense_test : Dense t
  dense : ∀ F : Sector T, Fields F.theory → ∀ (v : F.U.smooth) (k : ℕ), ∀ s > 0,
    ∃ X ∈ Submodule.span ℂ A, ‖(F.U.energy k (v - vec F X) : F.H)‖ < s

theorem exists_family {T : Theory} (hL : LabelSpaces T) : Nonempty (Family T) := by
  obtain ⟨B, cB, sB⟩ := labels_span hL
  obtain ⟨t, ht, ct, dt⟩ := dense_part compact_separable
  have := cB.to_subtype
  have := ct.to_subtype
  let ι := (B × t) ⊕ (Fin 2 ⊕ (Fin 2 ⊕ Fin 4))
  let act : ι → Combo T →ₗ[ℂ] Combo T :=
    Sum.elim (fun p => LatticeDag.Sectors.op p.1.1 p.2.1) (Sum.elim SectorCharge.dc (Sum.elim SectorCharge.db SectorCharge.dp))
  let ev : List ι → Combo T := fun l => l.foldr (fun i X => act i X) (SectorCharge.one T)
  let A := Set.range ev
  have cl (i : ι) : ∀ X ∈ A, act i X ∈ A := by rintro _ ⟨l, rfl⟩; exact ⟨i :: l, rfl⟩
  have cop : ∀ b ∈ B, ∀ f ∈ t, ∀ X ∈ A, LatticeDag.Sectors.op b f X ∈ A := fun b hb f hf => cl (.inl (⟨b, hb⟩, ⟨f, hf⟩))
  have h1 : SectorCharge.one T ∈ A := ⟨[], rfl⟩
  refine ⟨⟨A, B, t, Set.countable_range ev, ?_, h1, fun α => cl (.inr (.inl α)), fun α => cl (.inr (.inr (.inl α))),
    fun μ => cl (.inr (.inr (.inr μ))), cop, sB, ?_, fun F hF v k s s0 => ?_⟩⟩
  · rintro _ ⟨l, rfl⟩
    induction l with
    | nil => exact one_mem
    | cons i l ih =>
      change act i (ev l) ∈ _
      rcases i with p | α | α | μ
      exacts [op_mem (ht p.2.2) ih, dc_mem α ih, db_mem α ih, dp_mem μ ih]
  · intro f
    obtain ⟨u, cu, -, tu⟩ := exists_cut f
    have := closure_mono dt (mem_closure_of_tendsto tu (Eventually.of_forall cu))
    rwa [closure_closure] at this
  let S := Submodule.span ℂ A
  have Sop : ∀ b ∈ B, ∀ f ∈ t, ∀ X ∈ S, LatticeDag.Sectors.op b f X ∈ S := fun b hb f hf => by
    have : S ≤ S.comap (LatticeDag.Sectors.op b f) := Submodule.span_le.mpr fun X hX => Submodule.subset_span (cop b hb f hf X hX)
    exact fun X hX => this hX
  let K : Submodule ℂ F.U.smooth :=
    { carrier := {v | ∀ k, ∀ s > 0, ∃ X ∈ S, ‖(F.U.energy k (v - vec F X) : F.H)‖ < s}
      zero_mem' := fun k s s0 => ⟨0, zero_mem S, by simpa using s0⟩
      add_mem' := fun {v w} hv hw k s s0 => by
        obtain ⟨X, hX, a⟩ := hv k (s / 2) (by positivity)
        obtain ⟨Y, hY, b⟩ := hw k (s / 2) (by positivity)
        refine ⟨X + Y, add_mem hX hY, ?_⟩
        rw [map_add, add_sub_add_comm, map_add, Submodule.coe_add]
        exact (norm_add_le _ _).trans_lt (by linarith)
      smul_mem' := fun c v hv k s s0 => by
        obtain ⟨X, hX, a⟩ := hv k (s / (‖c‖ + 1)) (by positivity)
        rw [lt_div_iff₀ (by positivity)] at a
        refine ⟨c • X, S.smul_mem c hX, ?_⟩
        rw [map_smul, ← smul_sub, map_smul, Submodule.coe_smul, norm_smul]
        nlinarith [norm_nonneg (F.U.energy k (v - vec F X) : F.H)] }
  have Kop (V : T.L) (h : Test) (hh : HasCompactSupport h) (v) (hv : v ∈ K) : F.field V h v ∈ K := by
    have : V ∈ Submodule.span ℂ B := sB ▸ Submodule.mem_top
    induction this using Submodule.span_induction with
    | zero => rw [map_zero]; exact zero_mem K
    | add V W _ _ a b => rw [map_add]; exact add_mem a b
    | smul c V _ a => rw [map_smul]; exact Submodule.smul_mem K c a
    | mem b hb =>
      intro k s s0
      obtain ⟨N, q, cq, qn, q0, bd⟩ := field_le' hF b k
      have o : IsOpen {f | ‖(F.U.energy k (F.field b h v) : F.H) - F.U.energy k (F.field b f v)‖ < s / 2} :=
        isOpen_lt (continuous_const.sub (field_cont hF b k v)).norm continuous_const
      obtain ⟨f, hf, tf⟩ := mem_closure_iff.mp (dt hh) _ o (by simp [s0])
      obtain ⟨X, hX, hc⟩ := hv N (s / 2 / (q f + 1)) (by have := qn f; positivity)
      refine ⟨LatticeDag.Sectors.op b f X, Sop b hb f tf X hX, ?_⟩
      have e : F.field b h v - vec F (LatticeDag.Sectors.op b f X) = (F.field b h v - F.field b f v) + F.field b f (v - vec F X) := by
        rw [vec_op, map_sub]; abel
      rw [e, map_add, map_sub, Submodule.coe_add, Submodule.coe_sub]
      refine (norm_add_le _ _).trans_lt ?_
      have := bd f (v - vec F X)
      have qf := qn f
      rw [lt_div_iff₀ (by positivity)] at hc
      have hf : ‖(F.U.energy k (F.field b h v) : F.H) - F.U.energy k (F.field b f v)‖ < s / 2 := hf
      change ‖(F.U.energy k (F.field b f (v - vec F X)) : F.H)‖ ≤ _ at this
      nlinarith [norm_nonneg (F.U.energy N (v - vec F X) : F.H)]
  have Kloc : F.theory.localVectors ≤ K := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨l, hl, rfl⟩
    induction l with
    | nil => exact fun k s s0 => ⟨SectorCharge.one T, Submodule.subset_span h1, by
        have : vec F (SectorCharge.one T) = F.Ω := vecAt_one F F.Ω
        rw [this]; simpa using s0⟩
    | cons p l ih =>
      rw [List.map_cons, List.prod_cons]
      exact Kop p.1 p.2 (hl p (List.mem_cons_self ..)) _ (ih fun q hq => hl q (List.mem_cons_of_mem _ hq))
  obtain ⟨w, hw, h1⟩ := hF.cyclic v k (s / 2) (by positivity)
  obtain ⟨X, hX, hc⟩ := Kloc hw k (s / 2) (by positivity)
  refine ⟨X, hX, ?_⟩
  have e : v - vec F X = (v - w) + (w - vec F X) := by abel
  rw [e, map_add, Submodule.coe_add]
  exact (norm_add_le _ _).trans_lt (by linarith)

end SectorCharge
