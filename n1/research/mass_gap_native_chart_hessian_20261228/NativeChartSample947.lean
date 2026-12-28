import XuGap.NativeChartLip947
import XuGap.NativeGridIntegerShift947
namespace XuGap.NativeChartSample947
noncomputable section
open Real Set
open scoped BigOperators
open XuGap.NativeGridCells947 XuGap.NativeGridShift947 XuGap.NativeGridIntegerShift947
open XuGap.NativeChartPartition947 XuGap.NativeChartProduct947 XuGap.NativeChartLip947

def chartLift (c:Chart) (x:Position):Position:=
  fun i=>x i-(⌊x i-chartCenter (c i)+1/2⌋:ℝ)

theorem chartLift_centered (c:Chart) (x:Position) (i:Fin 4) : |chartLift c x i-chartCenter (c i)|≤1/2:=by
  unfold chartLift
  have h0:=Int.floor_le (x i-chartCenter (c i)+1/2)
  have h1:=Int.lt_floor_add_one (x i-chartCenter (c i)+1/2)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem chartCutoff_integer_period (c:Chart) (x:Position) (m:Fin 4→ℤ) :
    chartCutoff c (fun i=>x i+(m i:ℝ))=chartCutoff c x:=by
  unfold chartCutoff
  apply Finset.prod_congr rfl
  intro i hi
  simpa using (chartAxisCutoff_periodic (c i)).int_mul (m i) (x i)

theorem chartLift_cutoff (c:Chart) (x:Position) : chartCutoff c (chartLift c x)=chartCutoff c x:=by
  let m : Fin 4 → ℤ := fun i=> -⌊x i-chartCenter (c i)+1/2⌋
  have hh : chartLift c x=(fun i=>x i+(m i:ℝ)):=by
    funext i
    unfold chartLift m
    push_cast
    ring
  rw [hh,chartCutoff_integer_period]

theorem chartLift_support (c:Chart) (x:Position) (h:chartCutoff c x≠0) :
    ∀ i,|chartLift c x i-chartCenter (c i)|<1/3:=by
  apply chartCutoff_support _ _ (chartLift_centered c x)
  rwa [chartLift_cutoff]

def sampledChartCutoff (n:ℕ) (c:Chart) (j:Site n):ℝ:=chartCutoff c (corner n j)

theorem sampledChart_partition (n:ℕ) (j:Site n) :
    ∑ c:Chart,(sampledChartCutoff n c j)^2=1:=chartCutoff_square_partition _

/-- Exact wrapped coordinate-edge jump on the actual finite grid
with one integer-periodic correction, not a large gauge seam jump. -/
theorem sampledChart_edge_identity (n:ℕ) (hn:0<n) (c:Chart) (i:Fin 4) (j:Site n) :
    sampledChartCutoff n c (nextSite n hn i j)=chartCutoff c (shiftCoord i (1/(n:ℝ)) (corner n j)) := by
  have hn':0<(n:ℝ):=by exact_mod_cast hn
  by_cases h:(j i).val+1<n
  · have hh : corner n (nextSite n hn i j)=shiftCoord i (1/(n:ℝ)) (corner n j):=by
      funext r
      by_cases hr:r=i
      · subst r
        simp [corner,nextSite,shiftCoord,Nat.mod_eq_of_lt h,add_div]
      · simp [corner,nextSite,shiftCoord,hr]
    rw [sampledChartCutoff,hh]
  · have he:(j i).val+1=n:=by omega
    have hh : shiftCoord i (1/(n:ℝ)) (corner n j)=shiftCoord i 1 (corner n (nextSite n hn i j)):=by
      funext r
      by_cases hr:r=i
      · subst r
        simp only [corner,shiftCoord,nextSite,Function.update_self,he,Nat.mod_self,Nat.cast_zero,zero_div,zero_add]
        rw [←add_div]
        have he' : ((j i).val:ℝ)+1=n:=by exact_mod_cast he
        rw [he',div_self hn'.ne']
      · simp [corner,nextSite,shiftCoord,hr]
    rw [hh,chartCutoff_unit_period]
    rfl

theorem sampledChart_edge_lipschitz : ∃ L:ℝ,0≤L ∧ ∀ (n:ℕ) (hn:0<n) c i j,
    |sampledChartCutoff n c (nextSite n hn i j)-sampledChartCutoff n c j|≤L/(n:ℝ):=by
  obtain ⟨L,hL,hLip⟩:=chartCutoff_global_lipschitz
  refine ⟨L,hL,?_⟩
  intro n hn c i j
  have hn':0<(n:ℝ):=by exact_mod_cast hn
  rw [sampledChart_edge_identity,sampledChartCutoff]
  apply (hLip c _ _).trans
  have hnorm : ‖shiftCoord i (1/(n:ℝ)) (corner n j)-corner n j‖≤1/(n:ℝ):=by
    rw [pi_norm_le_iff_of_nonneg (by positivity : 0≤1/(n:ℝ))]
    intro r
    by_cases hr:r=i
    · subst r
      simp [shiftCoord,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤1/(n:ℝ))]
    · simp [shiftCoord,hr,show 0≤1/(n:ℝ) by positivity]
  simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hnorm hL

/-- Physically each of the actual sixteen cutoffs has nearest-grid
difference O(1/n), and its squared edge-difference sum also has
the original O(n^-2) size. -/
theorem sampledChart_edge_square : ∃ C:ℝ,0≤C ∧ ∀ (n:ℕ) (hn:0<n) i j,
    ∑ c:Chart,(sampledChartCutoff n c (nextSite n hn i j)-sampledChartCutoff n c j)^2≤(C/(n:ℝ))^2:=by
  obtain ⟨L,hL,hLip⟩:=sampledChart_edge_lipschitz
  refine ⟨4*L,by positivity,?_⟩
  intro n hn i j
  have hn':0<(n:ℝ):=by exact_mod_cast hn
  calc
    _≤∑ c:Chart,(L/(n:ℝ))^2:=Finset.sum_le_sum (fun c _=>by
      have hh:=pow_le_pow_left₀ (abs_nonneg _) (hLip n hn c i j) 2
      simpa only [sq_abs] using hh)
    _ = _ := by simp [Chart,Fintype.card_pi]; ring

end
end XuGap.NativeChartSample947
#print axioms XuGap.NativeChartSample947.chartLift_centered
#print axioms XuGap.NativeChartSample947.chartCutoff_integer_period
#print axioms XuGap.NativeChartSample947.chartLift_cutoff
#print axioms XuGap.NativeChartSample947.chartLift_support
#print axioms XuGap.NativeChartSample947.sampledChart_partition
#print axioms XuGap.NativeChartSample947.sampledChart_edge_identity
#print axioms XuGap.NativeChartSample947.sampledChart_edge_lipschitz
#print axioms XuGap.NativeChartSample947.sampledChart_edge_square
