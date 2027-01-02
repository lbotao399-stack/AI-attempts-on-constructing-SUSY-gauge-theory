import Su2Exchange.Layer

/-! Interior links are controlled by the transverse offsets later in the prescribed order. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]

open XuGap.Su2Construction.Block XuGap.Su2Construction.Quartic
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open SeaRoots OriginalMeasure OriginalMeasure.Occupied WardGram
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
open scoped Classical Matrix Matrix.L2OpNorm ComplexConjugate
attribute [local instance] slot_nonzero
variable {n : ℕ}
open Network Fine Weighted
variable [NeZero n] {β m : ℝ} {d : Window} {V : Config n} {z : Remaining n → SU2}
variable {s : ℝ} {f : Slot (n*3) → (Remaining n → SU2) → ℝ}
variable {p : I → Site (n*3)} {J N : ℕ} {D : ℝ}
variable {Y : Type} {P : (I → Y) → Remaining n → SU2} {u : Y → ℝ} {R δ : ℝ}

variable {x : Site n} {u : Site 3} {μ ν : Fin 4} {ε : ℝ}

def Faces (U : Config (n*3)) (x : Site n) (ε : ℝ) :=
  ∀ (u : Site 3) (μ ν : Fin 4), μ ≠ ν → coord u ν ≠ 2 → faceSize U (cells n (x,u)) μ ν ≤ ε

def edge (V : Config n) (z : Remaining n → SU2) (x : Site n) (u : Site 3) (μ : Fin 4) :=
  fundamental (slice V z (cells n (x,u),μ))

theorem at_neighbor (v : Site 3) (hν : coord v ν ≠ 2)
    (hμν : μ ≠ ν) (hv : ∀ k, ν < k → k ≠ μ → coord v k = 0)
    (hμ : ν < μ → coord v μ = 2) :
    slice V z (advance (cells n (x,v)) μ,ν) = 1 := by
  rw [next_cell]
  apply tree_edge
  · rw [coord_step,if_neg hμν]
    exact hν
  intro k hk
  rw [coord_step]
  by_cases he : μ = k
  · subst k
    rw [if_pos rfl,hμ hk]
    rfl
  rw [if_neg he,hv k hk (Ne.symm he)]

theorem local_step (h : Faces (slice V z) x ε) (hμν : μ ≠ ν) (hu : coord u ν ≠ 0)
    (h' : ∀ k, ν < k → k ≠ μ → coord u k = 0)
    (hμ : ν < μ → coord u μ = 2) :
    ‖edge V z x u μ - edge V z x (retreat u ν) μ‖ ≤
      ε + ‖(1:Mat2) - edge V z x (retreat u ν) ν‖ := by
  have ht := (next_digit hu).1
  have hv (k) (hk : ν < k) (hne : k ≠ μ) : coord (retreat u ν) k = 0 := by
    rw [Torus.coord_retreat,if_neg (ne_of_gt hk),h' k hk hne]
  have hp (hlt : ν < μ) : coord (retreat u ν) μ = 2 := by
    rw [Torus.coord_retreat,if_neg hμν,hμ hlt]
  have he := slide (slice V z) (cells n (x,retreat u ν)) μ ν
    (at_neighbor (retreat u ν) ht hμν hv hp)
  rw [next_cell,cellSite,if_neg ht,ActualU1WilsonFrameU01.advance_retreat] at he
  exact he.trans (add_le_add_right (h (retreat u ν) μ ν hμν ht) _)

omit [NeZero n] in
theorem no_later (V : Config n) (z : Remaining n → SU2) (x : Site n) (u : Site 3)
    (ν : Fin 4) (hu : coord u ν ≠ 2) (h : ∀ k, ν < k → coord u k = 0) :
    edge V z x u ν = 1 := by
  rw [edge,tree_edge V z x u ν hu h,fund_one]

theorem interior (h : Faces (slice V z) x ε) (he : 0 ≤ ε) (hμ : coord u μ ≠ 2) :
    ‖(1:Mat2) - edge V z x u μ‖ ≤ offset u (later μ) * ε := by
  induction u using (measure (fun w => offset w (later μ))).wf.induction with
  | h u ih =>
    rcases last_digit u (later μ) with h0|⟨ν,hν,hu,h',hd⟩
    · rw [no_later V z x u μ hμ (fun k hk => h0 k (mem_filter.mpr ⟨mem_univ _,hk⟩)),
        sub_self,norm_zero]
      positivity
    have hlt := (mem_filter.mp hν).2
    have hv (k) (hk : ν < k) : coord u k = 0 :=
      h' k (mem_filter.mpr ⟨mem_univ _,lt_trans hlt hk⟩) hk
    have hm : coord (retreat u ν) μ ≠ 2 := by
      rw [Torus.coord_retreat,if_neg hlt.ne]
      exact hμ
    have hstep := local_step h hlt.ne hu (fun k hk _ => hv k hk)
      (fun h => (lt_asymm hlt h).elim)
    have hz (k) (hk : ν < k) : coord (retreat u ν) k = 0 := by
      rw [Torus.coord_retreat,if_neg (ne_of_gt hk),hv k hk]
    rw [no_later V z x _ ν (next_digit hu).1 hz,sub_self,norm_zero,add_zero] at hstep
    have hi := ih (retreat u ν) (show offset (retreat u ν) (later μ) < offset u (later μ)
      by omega) hm
    rw [← hd,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (edge V z x (retreat u ν) μ) _).trans
    rw [norm_sub_rev (edge V z x (retreat u ν) μ)]
    exact add_le_add hi hstep

end XuGap.Su2Construction.Exchange
end

/-! Every transverse decrement at a crossing costs at most three faces in the very same cell. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]

open XuGap.Su2Construction.Block XuGap.Su2Construction.Quartic
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open SeaRoots OriginalMeasure OriginalMeasure.Occupied WardGram
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
open scoped Classical Matrix Matrix.L2OpNorm ComplexConjugate
attribute [local instance] slot_nonzero
variable {n : ℕ}
open Network Fine Weighted
variable [NeZero n] {β m : ℝ} {d : Window} {V : Config n} {z : Remaining n → SU2}
variable {s : ℝ} {f : Slot (n*3) → (Remaining n → SU2) → ℝ}
variable {p : I → Site (n*3)} {J N : ℕ} {D : ℝ}
variable {Y : Type} {P : (I → Y) → Remaining n → SU2} {u : Y → ℝ} {R δ : ℝ}

variable {x : Site n} {u : Site 3} {μ ν : Fin 4} {ε : ℝ}

omit [NeZero n] in
theorem anchor (V : Config n) (z : Remaining n → SU2) (x : Site n) (μ : Fin 4) :
    edge V z x (axis μ 2) μ = fundamental (V (x,μ)) := by
  have ha (i : Fin 3) (hi : i ≠ 2) : slice V z (piece (x,μ) i) = 1 := by
    apply tree_edge V z x (axis μ i) μ ((axis_self _ _).symm ▸ hi)
    intro k hk
    fin_cases μ <;> fin_cases k <;> first | rfl | exact (by omega)
  have h := congrFun (rebuild_path V (attach z)) (x,μ)
  change slice V z (piece (x,μ) 0) * slice V z (piece (x,μ) 1) *
    slice V z (piece (x,μ) 2) = _ at h
  rw [ha 0 (by decide),ha 1 (by decide),one_mul,one_mul] at h
  exact congrArg fundamental h

theorem exposed_cost (h : Faces (slice V z) x ε) (he : 0 ≤ ε)
    (hu : coord u ν ≠ 0) (h' : ∀ k, ν < k → k ≠ μ → coord u k = 0) :
    ‖(1:Mat2) - edge V z x (retreat u ν) ν‖ ≤ 2*ε := by
  apply (interior h he (next_digit hu).1).trans
  apply mul_le_mul_of_nonneg_right _ he
  have ht (k) (hk : k ∈ later ν) (hne : k ≠ μ) :
      (coord (retreat u ν) k).val = 0 := by
    have hlt := (mem_filter.mp hk).2
    rw [Torus.coord_retreat,if_neg (ne_of_gt hlt),h' k hlt hne]
    rfl
  have hh : offset (retreat u ν) (later ν) ≤ 2 := by
    unfold offset
    by_cases hμ : μ ∈ later ν
    · rw [sum_eq_single_of_mem μ hμ ht]
      exact Nat.le_of_lt_succ (coord _ μ).isLt
    rw [sum_eq_zero fun k hk => ht k hk (by rintro rfl; contradiction)]
    omega
  exact_mod_cast hh

theorem axial_base (u : Site 3) (μ : Fin 4) (hμ : coord u μ = 2)
    (hz : ∀ k ∈ transverse μ, coord u k = 0) : u = axis μ 2 := by
  apply Block.coord_ext
  intro k
  by_cases he : k = μ
  · subst k
    rw [hμ,axis_self]
  rw [hz k (mem_erase.mpr ⟨he,mem_univ _⟩)]
  fin_cases μ <;> fin_cases k <;> first | rfl | exact (he rfl).elim

theorem crossing (h : Faces (slice V z) x ε) (he : 0 ≤ ε) (hμ : coord u μ = 2) :
    ‖fundamental (V (x,μ))-edge V z x u μ‖ ≤ 3 * offset u (transverse μ) * ε := by
  induction u using (measure (fun w => offset w (transverse μ))).wf.induction with
  | h u ih =>
    rcases last_digit u (transverse μ) with h0|⟨ν,hν,hu,h',hd⟩
    · rw [axial_base u μ hμ h0,anchor,sub_self,norm_zero]
      positivity
    have hne := (mem_erase.mp hν).1
    have hv (k) (hk : ν < k) (hc : k ≠ μ) : coord u k = 0 :=
      h' k (mem_erase.mpr ⟨hc,mem_univ _⟩) hk
    have hm : coord (retreat u ν) μ = 2 := by
      rw [Torus.coord_retreat,if_neg hne.symm,hμ]
    have hstep := (local_step h hne.symm hu hv (fun _ => hμ)).trans
      (add_le_add_left (exposed_cost h he hu hv) _)
    have hi := ih (retreat u ν)
      (show offset (retreat u ν) (transverse μ) < offset u (transverse μ) by omega) hm
    apply (norm_sub_le_norm_sub_add_norm_sub _ (edge V z x (retreat u ν) μ) _).trans
    rw [norm_sub_rev (edge V z x (retreat u ν) μ)]
    apply (add_le_add hi hstep).trans_eq
    rw [← hd,Nat.cast_add,Nat.cast_one]
    ring

end XuGap.Su2Construction.Exchange
end

/-! The honest compact slice lies in a uniform fundamental-link chart. No flatness of the coarse data is needed. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]

open XuGap.Su2Construction.Block XuGap.Su2Construction.Quartic
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open SeaRoots OriginalMeasure OriginalMeasure.Occupied WardGram
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
open scoped Classical Matrix Matrix.L2OpNorm ComplexConjugate
attribute [local instance] slot_nonzero
variable {n : ℕ}
open Network Fine Weighted
variable [NeZero n] {β m : ℝ} {d : Window} {V : Config n} {z : Remaining n → SU2}
variable {s : ℝ} {f : Slot (n*3) → (Remaining n → SU2) → ℝ}
variable {p : I → Site (n*3)} {J N : ℕ} {D : ℝ}
variable {Y : Type} {P : (I → Y) → Remaining n → SU2} {u : Y → ℝ} {R δ : ℝ}

variable {x : Site n} {u : Site 3} {μ ν : Fin 4} {ε : ℝ}

/-- At a cell crossing use the actual coarse link, including every toron. -/
def baseLink (V : Config n) (e : Link (n*3)) : SU2 :=
  let r := (cells n).symm e.1
  if coord r.2 e.2 = 2 then V (r.1,e.2) else 1

def baseFree (V : Config n) (e : Remaining n) := baseLink V e.val.val

theorem fill (h : Faces (slice V z) x ε) (he : 0 ≤ ε) (u : Site 3) (μ : Fin 4) :
    ‖fundamental (baseLink V (cells n (x,u),μ))-edge V z x u μ‖ ≤ 18*ε := by
  simp only [baseLink,Equiv.symm_apply_apply]
  have hc : (offset u (transverse μ) : ℝ) ≤ 6 := by exact_mod_cast offset_cap u μ
  split_ifs with hμ
  · exact (crossing h he hμ).trans (mul_le_mul_of_nonneg_right (by linarith) he)
  rw [fund_one]
  apply (interior h he hμ).trans
  have hsub : later μ ⊆ transverse μ := fun k hk => mem_erase.mpr
    ⟨ne_of_gt (mem_filter.mp hk).2,mem_univ _⟩
  have hq : offset u (later μ) ≤ offset u (transverse μ) :=
    sum_le_sum_of_subset hsub
  apply mul_le_mul_of_nonneg_right _ he
  exact (Nat.cast_le.mpr hq).trans (hc.trans (by norm_num))

theorem fill_free {l : Remaining n → SU2} (e : Remaining n)
    (h : Faces (slice V l) ((cells n).symm e.val.val.1).1 ε) (he : 0 ≤ ε) :
    ‖fundamental (baseFree V e) - fundamental (l e)‖ ≤ 18*ε := by
  have h' := fill h he ((cells n).symm e.val.val.1).2 e.val.val.2
  rw [edge,Prod.mk.eta,Equiv.apply_symm_apply,Prod.mk.eta,slice,rebuild_free,attach_free] at h'
  exact h'

theorem face_cap (h : gaugeDensity β (slice V z) ≠ 0) (x : Site n) :
    Faces (slice V z) x (1/120) := by
  intro u μ ν hn _
  rcases lt_or_gt_of_ne hn with hlt|hlt
  · exact (actual_plaquette_admitted β _ h _ _ _ hlt).le
  rw [swap_face]
  exact (actual_plaquette_admitted β _ h _ _ _ hlt).le

theorem admitted_chart (h : gaugeDensity β (slice V z) ≠ 0) (e : Remaining n) :
    ‖fundamental (baseFree V e) - fundamental (z e)‖ ≤ 3/20 :=
  (fill_free e (face_cap h _) (by norm_num)).trans (by norm_num)

end XuGap.Su2Construction.Exchange
end
