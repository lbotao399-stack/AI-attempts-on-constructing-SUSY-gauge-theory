import PairedColumn
import WordSource

/-! # Mixed physical columns at fixed links

Only the actual occupied colour-pair estimate is used. A positive auxiliary
source supported on the insertion sites suffices. A second choice gives
the uniform massive gluino integral, at the very same links.
-/
set_option maxRecDepth 5500
set_option maxHeartbeats 420000
namespace Paper.Occupied
open ConnectedCutoff
noncomputable section
variable {N : ℕ+} {j : ℕ} {C d : ℝ}
    (cut : Lattice N) (U : GaugeField N) (hu : Regular U) (V : GaugeField (N*2))
    (hd : 0 < d) (x : Fin j → Lattice N) (hx : Function.Injective x)
    (l : Fin j → Field) (Z : Matrix Field Field ℂ)
include hu hd hx

theorem paired_column_factorial (hC : 0 ≤ C)
    (hb : ∀ (v : List ((Lattice N × Bool) × Fin 3)) (w : List (Component N)),
      ((v.map fun p => p.1.1) ++ w.map Prod.fst).Nodup →
      d^(2*v.length+w.length) * ‖pairedReading cut U v (word w)‖ ≤ (w.length.factorial:ℝ) * C) :
    ‖amplitude cut U (column x l Z V)‖ ≤
      (∏ i, ∑ m, ‖Z (l i) m‖ * pairedFactor d m) * ((j.factorial:ℝ) * C) := by
  refine paired_column_uniform cut U hu V hd x hx l Z (cost:=fun k => (k.factorial:ℝ) * C)
    (fun v w h => hb v w (h.nodup_iff.mpr (List.nodup_ofFn_ofInjective hx)))
    (by positivity) fun m _ => ?_
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.factorial_le (pairedDegree_le m))) hC

theorem paired_column_factorial_parity (hC : 0 ≤ C)
    (hb : ∀ (v : List ((Lattice N × Bool) × Fin 3)) (w : List (Component N)),
      ((v.map fun p => p.1.1) ++ w.map Prod.fst).Nodup →
      d^(2*v.length+w.length) * ‖pairedReading cut U v (word w)‖ ≤ (w.length.factorial:ℝ) * C)
    (hZ : ∀ a b, ¬ (a.fermionic ↔ b.fermionic) → Z a b = 0) :
    ‖amplitude cut U (column x l Z V)‖ ≤
      (∏ i, ∑ m, ‖Z (l i) m‖ * pairedFactor d m) *
        (((∑ i, pairedDegree (l i)).factorial:ℝ) * C) := by
  exact paired_column_parity cut U hu V hd x hx l Z (cost:=fun k => (k.factorial:ℝ) * C)
    (fun v w h => hb v w (h.nodup_iff.mpr (List.nodup_ofFn_ofInjective hx)))
    (by positivity) hZ

theorem paired_column_sqrt (hC : 0 ≤ C)
    (hb : ∀ (v : List ((Lattice N × Bool) × Fin 3)) (w : List (Component N)),
      ((v.map fun p => p.1.1) ++ w.map Prod.fst).Perm (List.ofFn x) →
      d^(2*v.length+w.length) * ‖pairedReading cut U v (word w)‖ ≤ Real.sqrt w.length.factorial * C) :
    ‖amplitude cut U (column x l Z V)‖ ≤
      (∏ i, ∑ m, ‖Z (l i) m‖ * pairedFactor d m) * (Real.sqrt j.factorial * C) := by
  refine paired_column_uniform cut U hu V hd x hx l Z (cost:=fun k => Real.sqrt k.factorial * C)
    hb (by positivity) fun m _ => ?_
  exact mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt (Nat.cast_le.mpr (Nat.factorial_le (pairedDegree_le m)))) hC

omit hd hx in
theorem pairedReading_on_sites (s : (Lattice N × Bool) × Fin 3 → ℝ)
    (hs : ∀ p, p.1.1 ∈ List.ofFn x → s p = d)
    (v : List ((Lattice N × Bool) × Fin 3)) (w : List (Component N))
    (hp : ((v.map fun p => p.1.1) ++ w.map Prod.fst).Perm (List.ofFn x)) :
    d^(2*v.length+w.length) * ‖pairedReading cut U v (word w)‖ ≤
      Real.sqrt w.length.factorial * chiralMass cut U (fun i => s i ^ 2) [] := by
  have hv : v.map s = v.map (fun _ => d) := by
    refine List.map_congr_left fun p h => hs p ?_
    exact hp.mem_iff.mp (List.mem_append_left _ (List.mem_map.mpr ⟨p,h,rfl⟩))
  have hw : (w.map fun p => s (spinColour p)) = w.map (fun _ => d) := by
    refine List.map_congr_left fun p h => hs _ ?_
    exact hp.mem_iff.mp (List.mem_append_right _ (List.mem_map.mpr ⟨p,h,rfl⟩))
  have h := pairedReading_source cut U hu s v w
  simpa only [pairWeight,spinWeight,hv,hw,List.map_const',List.prod_replicate,
    ← pow_mul,← pow_add,Nat.mul_comm v.length 2] using h

theorem paired_column_source (s : (Lattice N × Bool) × Fin 3 → ℝ)
    (hs : ∀ p, p.1.1 ∈ List.ofFn x → s p = d) :
    ‖amplitude cut U (column x l Z V)‖ ≤
      (∏ i, ∑ m, ‖Z (l i) m‖ * pairedFactor d m) *
        (Real.sqrt j.factorial * chiralMass cut U (fun i => s i ^ 2) []) :=
  paired_column_sqrt cut U hu V hd x hx l Z (chiralMass_nonneg cut U _ _ hu (fun _ => sq_nonneg _))
    (pairedReading_on_sites cut U hu x s hs)

theorem paired_column_source_parity (s : (Lattice N × Bool) × Fin 3 → ℝ)
    (hs : ∀ p, p.1.1 ∈ List.ofFn x → s p = d)
    (hZ : ∀ a b, ¬ (a.fermionic ↔ b.fermionic) → Z a b = 0) :
    ‖amplitude cut U (column x l Z V)‖ ≤
      (∏ i, ∑ m, ‖Z (l i) m‖ * pairedFactor d m) *
        (Real.sqrt (∑ i, pairedDegree (l i)).factorial * chiralMass cut U (fun i => s i ^ 2) []) :=
  paired_column_parity cut U hu V hd x hx l Z
    (cost:=fun k => Real.sqrt k.factorial * chiralMass cut U (fun i => s i ^ 2) [])
    (pairedReading_on_sites cut U hu x s hs)
    (mul_nonneg (Real.sqrt_nonneg _) (chiralMass_nonneg cut U _ _ hu (fun _ => sq_nonneg _))) hZ

theorem paired_column_local :
    ‖amplitude cut U (column x l Z V)‖ ≤
      (∏ i, ∑ m, ‖Z (l i) m‖ * pairedFactor d m) *
        (Real.sqrt j.factorial * chiralMass cut U
          (fun p => if p.1.1 ∈ List.ofFn x then d^2 else 0) []) := by
  simpa only [ite_pow,zero_pow (by decide : 2 ≠ 0)] using
    paired_column_source cut U hu V hd x hx l Z
      (fun p => if p.1.1 ∈ List.ofFn x then d else 0) (fun p hp => if_pos hp)

theorem paired_column_mass (hm : d^2 < 1) :
    ‖amplitude cut U (column x l Z V)‖ ≤
      (∏ i, ∑ m, ‖Z (l i) m‖ * pairedFactor d m) *
        (Real.sqrt j.factorial * (gluinoIntegral cut U (d^2) 0).re) := by
  have h := paired_column_source cut U hu V hd x hx l Z (fun _ => d) (fun _ _ => rfl)
  rw [chiralMass_uniform cut U hu _ hm,massPoly_eval] at h
  exact h

theorem paired_column_mass_parity (hm : d^2 < 1)
    (hZ : ∀ a b, ¬ (a.fermionic ↔ b.fermionic) → Z a b = 0) :
    ‖amplitude cut U (column x l Z V)‖ ≤
      (∏ i, ∑ m, ‖Z (l i) m‖ * pairedFactor d m) *
        (Real.sqrt (∑ i, pairedDegree (l i)).factorial * (gluinoIntegral cut U (d^2) 0).re) := by
  have h := paired_column_source_parity cut U hu V hd x hx l Z (fun _ => d) (fun _ _ => rfl) hZ
  rw [chiralMass_uniform cut U hu _ hm,massPoly_eval] at h
  exact h

end
end Paper.Occupied
