import PairPositive
import ColourWord

/-! # Fixed-background positivity of every signed site product -/
set_option maxHeartbeats 750000
namespace Paper.Occupied
open Matrix
open scoped ComplexOrder
noncomputable section
variable {N : ℕ+} (cut : Lattice N) (U : GaugeField N)

private def pairIndex (p : (Lattice N × Bool) × Fin 3) : Lattice N × Fin 3 × Bool :=
  (p.1.1,p.2,p.1.2)

private theorem pairIndex_inj : Function.Injective (pairIndex (N:=N)) := by
  rintro ⟨⟨x,b⟩,a⟩ ⟨⟨y,c⟩,d⟩ h
  simp only [pairIndex,Prod.mk.injEq] at h
  rw [h.1,h.2.1,h.2.2]

private theorem pairIndex_eq (p : (Lattice N × Bool) × Fin 3) :
    gen (pairs N (pairIndex p,false)) * gen (pairs N (pairIndex p,true)) = colourPair p := by
  obtain ⟨⟨x,b⟩,a⟩ := p
  cases b <;> rfl

theorem colour_difference (v : List ((Lattice N × Bool) × Fin 3)) (hd : v.Nodup)
    (s : Lattice N × Fin 3 × Bool → ℂ) (hs : ∀ q ∈ v, s (pairIndex q) = 0) :
    sourceDifference (pairGenerating cut U) (v.map pairIndex) s =
      fiber cut U (gaussianOn (pairedSource (pairs N) s) * (v.map colourPair).prod) /
        sigmaConstant N := by
  induction v generalizing s with
  | nil => simp [sourceDifference,pairGenerating]
  | cons p v ih =>
    rw [List.nodup_cons] at hd
    have ha (z : ℂ) (q) (hq : q ∈ v) :
        Function.update s (pairIndex p) z (pairIndex q) = 0 := by
      rw [Function.update_of_ne (show pairIndex q ≠ pairIndex p from
        fun e => hd.1 (pairIndex_inj e ▸ hq))]
      exact hs q (List.mem_cons_of_mem _ hq)
    have hb : Function.update s (pairIndex p) 0 = s := by
      rw [← hs p List.mem_cons_self,Function.update_eq_self]
    simp only [List.map_cons,List.prod_cons,sourceDifference]
    rw [ih hd.2 _ (ha 1),ih hd.2 _ (ha 0),pairedSource_gaussian,hb,pairIndex_eq,
      one_smul,mul_add,mul_one,add_mul,map_add,add_div,add_sub_cancel_left,mul_assoc]

theorem colour_product_nonneg (hu : Regular U)
    (v : List ((Lattice N × Bool) × Fin 3)) :
    0 ≤ fiber cut U (v.map colourPair).prod / sigmaConstant N := by
  by_cases hd : v.Nodup
  · have he := pairGenerating_difference cut U hu (v.map pairIndex)
    rw [colour_difference cut U v hd _ (by simp)] at he
    have hz : pairedSource (pairs N) (fun _ => 0) = 0 := by
      ext i j
      simp [pairedSource]
    have hg : gaussianOn (0 : FieldOp N) = 1 := by
      simp [gaussianOn,form,Finset.sum_range_succ',pow_succ]
    rwa [hz,hg,one_mul] at he
  · rw [repeated_pair_zero colourPair (fun _ q => colourPair_commute q _)
      colourPair_square v hd,map_zero,zero_div]

theorem signed_product_nonneg (hu : Regular U) {j : ℕ} (v : Fin j → Lattice N × Bool) :
    0 ≤ fiber cut U (List.ofFn fun i => signedPair (v i)).prod / sigmaConstant N := by
  simp_rw [signedPair_colours]
  rw [colour_expansion v colourPair,map_sum,Finset.sum_div]
  refine Finset.sum_nonneg fun a _ => ?_
  simpa only [List.map_ofFn,Function.comp_def] using
    colour_product_nonneg cut U hu (List.ofFn fun i => (v i,a i))

end
end Paper.Occupied
