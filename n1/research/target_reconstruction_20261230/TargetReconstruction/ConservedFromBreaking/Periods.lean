import TargetReconstruction.ConservedFromBreaking.PeriodsExchange
import TargetReconstruction.ConservedFromBreaking.PeriodsIntegral
import TargetReconstruction.PointsFromWords

/-! Pass the conservation law to smeared words and then to distinct points. -/

namespace TargetReconstruction
open Paper Filter Complex Periodic Words
open scoped Topology SchwartzMap LineDeriv
noncomputable section
namespace WardPeriods

variable {V : Type} [AddCommGroup V] [Module ℂ V] {k : ℕ} {o : Ops V}
  {p : ℕ → ℝ} {S : ℕ → Word V → ℂ} {W : Word V → ℂ}
  {J : Fin 4 → V} {x : Fin k → Space} {ρ : ℝ} {f : Fin k → Test}

omit [AddCommGroup V] [Module ℂ V] in
/-- Small test functions stay separated on every sufficiently large torus. -/
theorem near_word (hp : Tendsto p atTop atTop) (hr : Shell.Room 1 ρ x)
    (hf : Near x ρ f) (v : Fin k → V) :
    Disjoined (word v f) ∧ ∀ᶠ m in atTop, Nice (p m) ρ (word v f) := by
  classical
  have fits : Shell.Fits x ρ ρ (Finset.univ.image v) (word v f) :=
    (Shell.Outer.empty hr.pos).append hr (v := v)
      (fun i => Finset.mem_image_of_mem v (Finset.mem_univ i)) hf
  have hd := fits.disjoined hr.pos
  refine ⟨hd, ?_⟩
  have bounds : ∀ᶠ m in atTop, ∀ i, ∀ a ∈ tsupport (f i), ‖a‖ ≤ p m / 2 - ρ := by
    refine eventually_all.mpr fun i => ?_
    obtain ⟨C,hC⟩ := (Assembly.compact hd i).isCompact.isBounded.exists_norm_le
    filter_upwards [hp.eventually (eventually_ge_atTop (2 * (C + ρ)))] with m hm a ha
    exact (hC a ha).trans (by linarith)
  filter_upwards [bounds] with m hm
  refine ⟨?_, ?_⟩
  · intro e he a ha μ
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp he
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le a μ).trans (hm i a ha)
  · simpa only [dist_eq_norm] using fits.sep

/-- The sum of the smeared derivatives is zero in any slot of the limit. -/
theorem weak (hp : PeriodicLaws o p S) (hw : WordLaws W S)
    (hv : ∀ w, Disjoined w → W w = value (pointsOf W) w)
    (ho : ∀ μ, o.par (J μ) = -J μ) (hc : ∀ᶠ m in atTop, ConservedAt (p m) (S m) J)
    (hr : Shell.Room 1 ρ x) (hf : Near x ρ f) (u : Fin k → V) (i : Fin k) :
    ∑ μ, value (pointsOf W) (word (Function.update u i (J μ))
      (Function.update f i (der μ (f i)))) = 0 := by
  let entry (a : V × Test) (j : Fin k) :=
    (Function.update u i a.1 j, Function.update f i a.2 j)
  obtain ⟨l,r,he⟩ := Assembly.slot entry i
    (fun a b j hj => by simp [entry, hj]) (0, f i)
  have eq (v : V) (g : Test) : word (Function.update u i v) (Function.update f i g) =
      l ++ (v,g) :: r := by
    simpa only [entry, Function.update_self, Words.word] using he (v,g)
  have hn := (near_word hp.periods hr hf (Function.update u i 0)).2
  have h0 := eq 0 (f i)
  rw [Function.update_eq_self] at h0
  rw [h0] at hn
  let w (μ : Fin 4) := word (Function.update u i (J μ)) (Function.update f i (der μ (f i)))
  have lim (μ : Fin 4) :
      Tendsto (fun m => S m (w μ)) atTop (𝓝 (value (pointsOf W) (w μ))) := by
    have hd : Disjoined (w μ) := Assembly.restrict
      (near_word hp.periods hr hf (Function.update u i (J μ))).1
      (Assembly.below_update (i := i) (a := der μ (f i)) (fun _ => Set.Subset.rfl)
        (SchwartzMap.tsupport_lineDerivOp_subset _ _))
    rw [← hv _ hd]
    exact hw.limit _ hd
  refine tendsto_nhds_unique_of_eventuallyEq (tendsto_finsetSum _ fun μ _ => lim μ)
    tendsto_const_nhds ?_
  filter_upwards [hn, hc] with m hm hm'
  change ∑ μ, S m (w μ) = 0
  simp only [w, eq]
  exact at_slot hp ho hm' hr.pos l r (f i) hm

theorem point_null (hp : PeriodicLaws o p S) (hw : WordLaws W S)
    (ho : ∀ μ, o.par (J μ) = -J μ) (hc : ∀ᶠ m in atTop, ConservedAt (p m) (S m) J)
    (D : Fin 4 → V →ₗ[ℂ] V)
    (hd : ∀ μ v k (i : Fin k) (u : Fin k → V) x, Function.Injective x →
      HasDerivAt (fun t : ℝ => pointsOf W k (Function.update x i (x i + t • axis μ))
        (Function.update u i v)) (pointsOf W k x (Function.update u i (D μ v))) 0) :
    IsNull (pointsOf W) (∑ μ, D μ (J μ)) := by
  obtain ⟨hs,hv⟩ := pointsFromWords V o W p S hp hw
  intro n i u y hy
  obtain ⟨r,hr⟩ := Shell.room (ℓ := 1) one_pos hy
  refine tendsto_nhds_unique_of_eventuallyEq (Point.limit (G := pointsOf W) hs _ hy)
    tendsto_const_nhds ?_
  filter_upwards [Ioo_mem_nhdsGT hr.pos] with t ht
  let g (j : Fin n) := Point.test t (y j)
  have hg : Near y r g := fun j => (Assembly.radial ht.1 ht.2.le (y j)).1
  have hu := (near_word hp.periods hr hg u).1
  change value (pointsOf W) (word (Function.update u i (∑ μ, D μ (J μ))) g) = 0
  rw [value_sum hs hu]
  have ibp (μ : Fin 4) := parts_word hs hu i (axis μ) (Function.update u i (J μ))
    (Function.update u i (D μ (J μ))) (hd μ (J μ) n i u)
  simp_rw [ibp]
  rw [Finset.sum_neg_distrib]
  exact neg_eq_zero.mpr (weak hp hw hv ho hc hr hg u i)

end WardPeriods

theorem conservedFromPeriods : ConservedFromPeriods := by
  intro V _ _ o o' j p S W D z y hp hw hl hd hc α
  have h := WardPeriods.point_null hp hw (WardPeriods.flow_odd hl z y α)
    (hc.mono fun _ hm => hm α) D hd
  simpa only [flow, map_smul] using h

end
end TargetReconstruction
