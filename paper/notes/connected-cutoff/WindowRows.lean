import WindowTotal

/-! # Recovering the total chiral probe from the actual mixing rows

The two rows can have arbitrary complex entries. A common linear
combination equal to (D,D) suffices, including for a singular mixing
matrix. Only time-ordered tests are used to pass to signed moments.
-/
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
namespace Paper.Occupied
open MeasureTheory Reflection ConnectedCutoff
open scoped SchwartzMap
noncomputable section
variable {N : ℕ+} {j : ℕ}

theorem totalBilinear_row_product (D : ℝ) (Z : Matrix Field Field ℂ) (w : Bool → ℂ)
    (hw : ∀ d : Bool, ∑ u : Bool, w u * Z (.bilinear u) (.bilinear d) = (D:ℂ))
    (b : Fin j → Bool) :
    (∏ i, totalBilinear D (.bilinear false) (.bilinear (b i))) =
      ∑ u : Fin j → Bool, (∏ i, w (u i)) *
        ∏ i, Z (.bilinear (u i)) (.bilinear (b i)) := by
  calc
    _ = ∏ i : Fin j, ∑ t : Bool, w t * Z (.bilinear t) (.bilinear (b i)) :=
      Finset.prod_congr rfl fun i _ => (hw (b i)).symm
    _ = _ := by
      rw [Finset.prod_univ_sum,Fintype.piFinset_univ]
      exact Finset.sum_congr rfl fun _ _ => Finset.prod_mul_distrib

variable (a β : ℝ) (c : SU2 → ℝ) (D : ℝ) (Z : Matrix Field Field ℂ) (w : Bool → ℂ)
    {μ : Measure (GaugeField (N*2))} [IsFiniteMeasure μ]
    (h : ∀ᵐ U ∂μ, Regular (fermionLinks U))
    (he : ∀ O : GaugeField (N*2) → Grassmann N, expectation β c O =
      baseMoment (opposite N) μ O / (massPartition (opposite N) μ 0 : ℂ))
    (hZ : ∀ b i k d, Z (.bilinear b) (.strength i k d) = 0)
    (hw : ∀ d : Bool, ∑ u : Bool, w u * Z (.bilinear u) (.bilinear d) = (D:ℂ))
include h he hZ hw

theorem totalBilinear_site_rows (x : Fin j → Lattice N) (hd : Function.Injective x) :
    expectation β c (column x (fun _ => .bilinear false) (totalBilinear D)) =
      ∑ u : Fin j → Bool, (∏ i, w (u i)) *
        expectation β c (column x (fun i => .bilinear (u i)) Z) := by
  have hu (u : Fin j → Bool) :
      expectation β c (column x (fun i => .bilinear (u i)) Z) =
        ∑ b : Fin j → Bool, (∏ i, Z (.bilinear (u i)) (.bilinear (b i))) *
          ((2:ℂ)^j * sigmaSiteMoment (opposite N) μ (fun i => (x i,b i))) :=
    (he _).trans (mixed_signed_reading _ h x hd u Z hZ)
  rw [he,mixed_signed_reading _ h x hd (fun _ => false) (totalBilinear D)
    (fun _ _ _ _ => rfl)]
  conv_rhs =>
    simp only [hu,Finset.mul_sum]
    rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [totalBilinear_row_product D Z w hw b,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _

variable (f : 𝓢(Fin j → Space,ℂ)) (hf : TimeOrdered f)
include hf

theorem totalBilinear_rows :
    latticeCorrelation (N:=N) a β c (totalBilinear D) (fun _ => .bilinear false) f =
      ∑ u : Fin j → Bool, (∏ i, w (u i)) *
        latticeCorrelation (N:=N) a β c Z (fun i => .bilinear (u i)) f := by
  unfold latticeCorrelation
  conv_rhs =>
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hz : f (fun i => position a (x i)) = 0
  · simp [hz]
  change (a:ℂ)^(4*j) * f (fun i => position a (x i)) *
      expectation β c (column x (fun _ => .bilinear false) (totalBilinear D)) =
    ∑ u : Fin j → Bool, (∏ i, w (u i)) *
      ((a:ℂ)^(4*j) * f (fun i => position a (x i)) *
        expectation β c (column x (fun i => .bilinear (u i)) Z))
  rw [totalBilinear_site_rows β c D Z w h he hZ hw x (ordered_sites_injective a x f hf hz),
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem totalBilinear_rows_norm :
    ‖latticeCorrelation (N:=N) a β c (totalBilinear D) (fun _ => .bilinear false) f‖ ≤
      ∑ u : Fin j → Bool, (∏ i, ‖w (u i)‖) *
        ‖latticeCorrelation (N:=N) a β c Z (fun i => .bilinear (u i)) f‖ := by
  rw [totalBilinear_rows a β c D Z w h he hZ hw f hf]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => ?_)
  rw [norm_mul,norm_prod]

theorem totalBilinear_rows_bound {C : ℝ}
    (hc : ∀ u : Fin j → Bool,
      ‖latticeCorrelation (N:=N) a β c Z (fun i => .bilinear (u i)) f‖ ≤ C) :
    ‖latticeCorrelation (N:=N) a β c (totalBilinear D) (fun _ => .bilinear false) f‖ ≤
      (∑ b : Bool, ‖w b‖)^j * C := by
  have hs : (∑ b : Bool, ‖w b‖)^j = ∑ u : Fin j → Bool, ∏ i, ‖w (u i)‖ := by
    rw [Finset.sum_pow',Fintype.piFinset_univ]
  refine (totalBilinear_rows_norm a β c D Z w h he hZ hw f hf).trans ?_
  rw [hs,Finset.sum_mul]
  exact Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hc u)
    (Finset.prod_nonneg fun _ _ => norm_nonneg _)

theorem totalBilinear_window_rows (hD : 0 ≤ D) (r : ℕ) (hp : ∀ y, 0 ≤ (f y).re)
    (hu : ∀ y, orderedWindow r y → 1 ≤ (f y).re) :
    |a|^(4*j) * (2*D)^j * chiralVariation μ a j r ≤
      ∑ u : Fin j → Bool, (∏ i, ‖w (u i)‖) *
        ‖latticeCorrelation (N:=N) a β c Z (fun i => .bilinear (u i)) f‖ :=
  (totalBilinear_window a β c D h he hD r f hf hp hu).trans
    ((Complex.re_le_norm _).trans (totalBilinear_rows_norm a β c D Z w h he hZ hw f hf))

theorem chiralWindow_rows_bound (r : ℕ) (hp : ∀ y, 0 ≤ (f y).re)
    (hu : ∀ y, orderedWindow r y → 1 ≤ (f y).re)
    (hb : ∀ b d : Bool, ‖Z (.bilinear b) (.bilinear d)‖ ≤ D)
    {C : ℝ} (hc : ∀ v : Fin j → Bool,
      ‖latticeCorrelation (N:=N) a β c Z (fun i => .bilinear (v i)) f‖ ≤ C)
    (u : Fin j → Bool) :
    ∑ x ∈ chiralWindow N a j r, ‖chiralSample N a β c Z u x‖ ≤
      (∑ b : Bool, ‖w b‖)^j * C := by
  have hD : 0 ≤ D := (norm_nonneg _).trans (hb false false)
  exact (chiralWindow_bound a β c Z u r μ h he hZ hb).trans
    ((totalBilinear_window a β c D h he hD r f hf hp hu).trans
      ((Complex.re_le_norm _).trans (totalBilinear_rows_bound a β c D Z w h he hZ hw f hf hc)))

end
end Paper.Occupied
