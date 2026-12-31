import TraceSpin.Last

/-! Right-sided separation on the original Euclidean data. Adapt the open ordering and parity argument of LatticeDag.Split.Separate to the last position. -/

noncomputable section

open Filter Topology Set Function
open scoped Topology SchwartzMap ComplexConjugate InnerProductSpace Matrix
open MeasureTheory Filter Set Complex GoT GoT.Theory GoT.WardLib LatticeGap LatticeGap.Xi Function
open LatticeDag LatticeDag.FieldNodes LatticeDag.Xi LatticeDag.Action LatticeDag.Symmetry
open LatticeDag.Split
namespace TraceSpin

variable {S : Schwinger} {G : Points} {o : Ops} {M : Mixture}

theorem silent_ordered (pt : PointClauses S G o) (rot : RotationClauses G o) (B : Built S G o M) {k : ℕ} (i : Fin k) (V : Fin k → Label) (hV : V i ∈ silent M)
    (hom : ∀ a, Hom o (V a)) (x : Fin k → E4) (hx : ∀ a b, a < b → x a 0 < x b 0) : G k x V = 0 := by
  rw [← B.value _ V x hx]
  have c (a : Fin k) (μ : Fin 4) : Continuous fun x : Fin k → E4 => x a μ := (EuclideanSpace.proj μ : E4 →L[ℝ] ℝ).continuous.comp (continuous_apply a)
  let O : Set (Fin k → E4) := (⋂ a, ⋂ b, {x | a < b → x a 0 < x b 0}) ∩ ((⋂ a, ⋂ b, {x | a ≠ b → x a 1 ≠ x b 1}) ∩ ⋂ a, {x | a ≠ i → x a 1 < x i 1})
  have hO : IsOpen O := by
    refine IsOpen.inter (isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b => ?_)
      (IsOpen.inter (isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b => ?_) (isOpen_iInter_of_finite fun a => ?_))
    · by_cases h : a < b
      · simpa [h] using isOpen_lt (c a 0) (c b 0)
      · simp [h]
    · by_cases h : a = b
      · simp [h]
      · simpa [h] using isOpen_ne_fun (c a 1) (c b 1)
    · by_cases h : a = i
      · simp [h]
      · simpa [h] using isOpen_lt (c a 1) (c i 1)
  let x₀ : Fin k → E4 := fun a => (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![a.val, if a = i then 1 else -(a.val : ℝ), 0, 0]
  have t0 (a) : x₀ a 0 = a.val := rfl
  have t1 (a) : x₀ a 1 = if a = i then 1 else -(a.val : ℝ) := rfl
  have o0 (a b : Fin k) (h : a < b) : x₀ a 0 < x₀ b 0 := by rw [t0, t0]; exact Nat.cast_lt.2 h
  have m : x₀ ∈ O := by
    refine ⟨mem_iInter.2 fun a => mem_iInter.2 fun b => o0 a b, mem_iInter.2 fun a => mem_iInter.2 fun b => fun n => ?_, mem_iInter.2 fun a => fun n => ?_⟩
    · rw [t1, t1]
      have pa : (0 : ℝ) ≤ a.val := Nat.cast_nonneg _
      have pb : (0 : ℝ) ≤ b.val := Nat.cast_nonneg _
      split_ifs with h h' h'
      · exact absurd (h.trans h'.symm) n
      · linarith
      · linarith
      · exact fun e => n (Fin.ext (Nat.cast_injective (neg_inj.mp e)))
    · rw [t1, t1, if_pos rfl, if_neg n]
      have pa : (0 : ℝ) ≤ a.val := Nat.cast_nonneg _
      linarith
  refine zero_of_open (B.continues k V).1 hO m o0 (fun y hy => ?_) hx
  obtain ⟨h1, h2, h3⟩ := hy
  simp only [mem_iInter, mem_setOf_eq] at h1 h2 h3
  rw [B.value k V y h1]
  exact highest_point pt rot B i V hV hom y (fun a b e => by_contra fun n => h2 a b n e) h3

theorem silent_le (pt : PointClauses S G o) (rot : RotationClauses G o) (B : Built S G o M) : silent M ≤ null G := by
  have hp (V) (hV : V ∈ silent M) : o.par V ∈ silent M := silent_rot B (-1,-1) hV
  have pp (V) : o.par (o.par V) = V := opar_opar V
  refine null_of_ordered pt _ hp fun k i V x hV hx => ?_
  have s2 (s : Finset (Fin k)) : ∀ V : Fin k → Label, V i ∈ silent M → (∀ a ∉ s, Hom o (V a)) → G k x V = 0 := by
    induction s using Finset.induction_on with
    | empty => exact fun V hV hom => silent_ordered pt rot B i V hV (fun a => hom a (Finset.not_mem_empty a)) x hx
    | insert a s _ ih =>
      intro V hV hom
      have part (W : Label) (hW : Hom o W) (hi : a = i → W ∈ silent M) : G k x (update V a W) = 0 := by
        refine ih _ ?_ fun b hb => ?_
        · by_cases e : i = a
          · subst e; rw [update_self]; exact hi rfl
          · rw [update_of_ne e]; exact hV
        · by_cases e : b = a
          · subst e; rw [update_self]; exact hW
          · rw [update_of_ne e]; exact hom b fun m => (Finset.mem_insert.mp m).elim e hb
      have split : V = update V a ((1 / 2 : ℂ) • (V a + o.par (V a)) + (1 / 2 : ℂ) • (V a - o.par (V a))) := by
        rw [← smul_add, add_add_sub_cancel, ← two_smul ℂ, smul_smul]
        norm_num
      rw [split, (G k x).map_update_add, part, part, add_zero]
      · right; rw [map_smul, map_sub, pp, ← smul_neg, neg_sub]
      · rintro rfl; exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hV (hp _ hV))
      · left; rw [map_smul, map_add, pp, add_comm]
      · rintro rfl; exact Submodule.smul_mem _ _ (Submodule.add_mem _ hV (hp _ hV))
  exact s2 Finset.univ V hV fun a ha => absurd (Finset.mem_univ a) ha

theorem orbit_zero (pt : PointClauses S G o) (rot : RotationClauses G o) (B : Built S G o M)
    (v : M.T.L) (hv : ∀ g f, M.T.field (M.T.rot g v) f M.T.Ω = 0) : v = 0 := by
  obtain ⟨V,rfl⟩ := B.onto v
  apply LinearMap.mem_ker.mp
  rw [B.ker]
  exact silent_le pt rot B (show V ∈ silent M from hv)

end TraceSpin

#print axioms TraceSpin.silent_ordered
#print axioms TraceSpin.silent_le
#print axioms TraceSpin.orbit_zero
