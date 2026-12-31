import TraceSpin.Center

/-! Average over the left central sign. The projection is exact at each scale while convergence of the two variations is used only in the limit. -/

noncomputable section

open Filter Topology Set Function
open Complex Matrix GoT.WardLib LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel
open Recon.Free Recon.Free.Tab
open GoT GoT.Theory LatticeGap
namespace TraceSpin

variable {T : Theory} {F : Frame freeM T}

theorem fixed_sum (f : F.Free3) (ro : LabelRotations T) {x : T.L} (hx : x ∈ T.dim 6)
    (g : SL2 × SL2) : T.rot g (x + T.rot (-1,1) x) = x + T.rot (-1,1) x := by
  obtain ⟨e, he⟩ := f.same 6
  have p := ro.rot_dim (-1,1) _ _ hx
  let v : T.dim 6 := ⟨x,hx⟩
  let w : T.dim 6 := ⟨_,p⟩
  have a : inc 6 (e (v + w)) = project (inc 6 (e v)) := by
    rw [map_add,he (-1,1) v w rfl,map_add]
    exact congrArg (inc 6 (e v) + ·) (inc_rot grade colour' _ (e v))
  have m := ro.rot_dim g _ _ (Submodule.add_mem (T.dim 6) hx p)
  have k : e ⟨_,m⟩ = e (v+w) := by
    rw [he g (v+w) ⟨_,m⟩ rfl]
    refine inc_inj (N := 6) ?_
    change inc 6 (rt 6 g (e (v+w))) = _
    rw [inc_rot grade colour',a]
    exact projected g (inc_low (e v))
  exact congrArg Subtype.val (e.injective k)

theorem free_active :
    freeM.δb 7 0 (freeM.δb 6 1 (pr 6 minus)) ≠ 0 := by
  intro e
  change dq 7 0 (dq 6 1 (pr 6 minus)) = 0 at e
  have h := congrArg (inc 8) e
  rw [inc_dq grade colour',inc_dq grade colour',inc_pr minus_low,first,map_zero] at h
  exact active h

theorem primitive (f : F.Free3) (ro : LabelRotations T) :
    ∃ x ∈ T.dim 6, (∀ g, T.rot g x = x) ∧ T.δb 1 x ∈ T.dim 7 ∧ T.δb 0 (T.δb 1 x) ≠ 0 := by
  let y := pr 6 minus
  have eq : freeM.rot 6 (-1,1) y = y := by
    apply inc_inj (N := 6)
    change inc 6 (rt _ _ (pr 6 minus)) = inc 6 (pr 6 minus)
    rw [inc_rot grade colour',inc_pr minus_low,fix_minus]
  let u : ℕ → T.L := fun i => ((F.J 6 i).symm y : T.L)
  let v : ℕ → T.L := fun i => u i + T.rot (-1,1) (u i)
  have t : F.To 6 id u y := F.lift _ id y
  have q : F.To 6 id v (y+y) := by
    have r := f.rot (-1,1) 6 id u y tendsto_id t
    rw [eq] at r
    exact t.add r
  have a := f.δb 1 6 id _ _ tendsto_id q
  have b := f.δb 0 7 id _ _ tendsto_id a
  obtain ⟨a',ha',-⟩ := a
  by_contra h
  push_neg at h
  have k (i : ℕ) : T.δb 0 (T.δb 1 (v i)) = 0 := by
    have hi : u i ∈ T.dim 6 := ((F.J 6 i).symm y).property
    refine h (v i) (add_mem hi (ro.rot_dim _ _ _ hi)) (fixed_sum f ro hi) ?_
    have hh := (a' i).property
    rw [ha' i] at hh
    exact (Submodule.smul_mem_iff _ (f.c_ne i)).1 hh
  have z := (b.congr (u' := fun _ => 0) (fun i => by rw [map_smul,k,smul_zero,smul_zero])).unique Frame.To.zero
  rw [map_add,map_add,← two_smul ℂ] at z
  exact free_active ((smul_eq_zero.mp z).resolve_left two_ne_zero)

end TraceSpin

#print axioms TraceSpin.fixed_sum
#print axioms TraceSpin.free_active
#print axioms TraceSpin.primitive
