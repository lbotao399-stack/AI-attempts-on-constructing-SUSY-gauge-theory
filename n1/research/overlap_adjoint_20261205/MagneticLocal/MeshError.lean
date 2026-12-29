import MeshColumn

/-!
# Local test on a single ordered terminal frame
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators ComplexConjugate
open Filter Topology MeasureTheory Matrix Module Submodule
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Config linkMeasure Site Op)
open XuGap.MagneticMixedDerivatives947 (MagCoord)
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 5000

variable {m n k : ℕ} [NeZero n] [NeZero m]
variable {σ : HistoryScale} {t : PrimaryHistory}
variable {S : MagneticScales} {p : PatchChoice} {W R J r e : ℝ}
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
variable {v : Chosen p S σ.provider.ceiling σ.provider.a r J R e}
variable {w : VacuumTime S σ.provider.ceiling σ.provider.a r W}
variable {U V : Config S.n} {b : Micro S} {d : ℝ}
local instance (b : Micro S) : NeZero b.side := ⟨(micro_side b).ne'⟩
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
variable {a : 2 < m} {i j : FlatSite m}

variable {B D : ℝ} {s : Selection} {K l : ℕ}
variable {F : Band U B} {T : Reading F l} {u y : Fields S.n}
variable {L : List Stencil} {z : Increments S.n}

theorem mesh_error (p : 0 ≤ D) (h : loops (seam U) (D*(S.n:ℝ)⁻¹^2))
    (g₀ : ready s B S.n K) (q : U ∈ patch (reference s.ε S.n) ((S.n:ℝ)⁻¹^4))
    (o : Ordered T) (k : normalizedTest L)
    (c : NormalTerms F D s L (sampleBox S.n (meshBox a i)) (sampleBox S.n (meshBox a j)) z e)
    (small : e ≤ 1/2) (short : stencilPrice L*shiftPrice D B*(S.n:ℝ)⁻¹ ≤ 1)
    (good : fullBudget F D s L e ≤ (m:ℝ)⁻¹^8/4)
    (pair : PairedRead F.F u y) :
    ∃ error : ℂ, ‖error‖ ≤ (m:ℝ)⁻¹^8/4 ∧
    Tendsto (fun l => wordRead T (fourColumns u y) (z.source l)) atTop
      (𝓝 (T.D.det * (modeRead (meshBox a i) (meshBox a j) u y + error))) := by
  obtain ⟨r,t,b⟩ := limit_marked p h g₀ q o k (sampled_cell a i _).2 (sampled_cell a j _).2
    c small short pair.left (graph_partner F pair.left) pair.right (graph_partner F pair.right)
    pair.un ((fieldJ_norm u).trans pair.un) pair.vn ((fieldJ_norm y).trans pair.vn)
  rw [creation_exact _ _ pair.left.2 pair.right.2] at b
  obtain ⟨f,hf,w⟩ := signed_error (reading_sign T o) (by positivity : (0:ℝ) ≤ (m:ℝ)⁻¹^8/4)
    (b.trans (mul_le_mul_of_nonneg_left good (determinant_nonnegative o)))
  exact ⟨f,hf,w ▸ t⟩

def meshMargin (S : MagneticScales) (m : ℕ) :=
  S.gauge * S.weight * (S.reduced * ((m:ℝ)⁻¹^8/2))

theorem mesh_margin_pos (S : MagneticScales) (m : ℕ) [NeZero m] : 0 < meshMargin S m :=
  mul_pos (mul_pos S.gauge_pos S.weight_pos) (mul_pos S.reduced_pos (half_pos (pow_pos (inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos m))) 8)))

theorem mesh_partial {t₀ : Terminal S K} {F : Band U t₀.B} {T : Reading F l}
    (p : 0 ≤ D) (h : loops (seam U) (D*(S.n:ℝ)⁻¹^2))
    (q : U ∈ patch (center t₀) ((S.n:ℝ)⁻¹^4))
    (o : Ordered T) (k : normalizedTest L)
    (c : NormalTerms F D t₀.s L (sampleBox S.n (meshBox a i)) (sampleBox S.n (meshBox a j)) z e)
    (small : e ≤ 1/2) (short : stencilPrice L*shiftPrice D t₀.B*(S.n:ℝ)⁻¹ ≤ 1)
    (good : fullBudget F D t₀.s L e ≤ (m:ℝ)⁻¹^8/4)
    (pair : PairedRead F.F u y)
    (valid : ∀ f : ℂ, ‖f‖ ≤ (m:ℝ)⁻¹^8/4 →
      (m:ℝ)⁻¹^8/2 < (modeRead (meshBox a i) (meshBox a j) u y + f).re)
    {x : ℝ} (price : -S.C*(1+S.x)*(S.n:ℝ)^4 ≤ x)
    (r : ℕ) : meshMargin S m ≤ compensated S x T (fourColumns u y) z r := by
  have b := uniform_marked p h t₀.timed q o k (sampled_cell a i _).2 (sampled_cell a j _).2
    c small short pair.left (graph_partner F pair.left) pair.right (graph_partner F pair.right)
    pair.un ((fieldJ_norm u).trans pair.un) pair.vn ((fieldJ_norm y).trans pair.vn) r
  rw [creation_exact _ _ pair.left.2 pair.right.2] at b
  obtain ⟨f,hf,eq⟩ := signed_error (reading_sign T o) (by positivity : (0:ℝ) ≤ (m:ℝ)⁻¹^8/4)
    (b.trans (mul_le_mul_of_nonneg_left good (determinant_nonnegative o)))
  obtain ⟨_,sign,det⟩ := ordered_volume t₀.s t₀.timed q S.hc t₀.small T o
  change S.reduced ≤ T.D.det.re at det
  rw [compensated,fourColumns,eq,original_weight,sign,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]
  have g : S.gauge ≤ Real.exp x := Real.exp_le_exp.mpr price
  exact mul_le_mul (mul_le_mul_of_nonneg_right g S.weight_pos.le)
    (mul_le_mul det (valid f hf).le (by positivity) (S.reduced_pos.le.trans det))
    (mul_nonneg S.reduced_pos.le (by positivity))
    (mul_nonneg (Real.exp_pos _).le S.weight_pos.le)

theorem mesh_lower {t₀ : Terminal S K} {F : Band U t₀.B} {T : Reading F l}
    (p : 0 ≤ D) (h : loops (seam U) (D*(S.n:ℝ)⁻¹^2))
    (q : U ∈ patch (center t₀) ((S.n:ℝ)⁻¹^4))
    (o : Ordered T) (k : normalizedTest L)
    (c : NormalTerms F D t₀.s L (sampleBox S.n (meshBox a i)) (sampleBox S.n (meshBox a j)) z e)
    (small : e ≤ 1/2) (short : stencilPrice L*shiftPrice D t₀.B*(S.n:ℝ)⁻¹ ≤ 1)
    (good : fullBudget F D t₀.s L e ≤ (m:ℝ)⁻¹^8/4)
    (pair : PairedRead F.F u y)
    (valid : ∀ f : ℂ, ‖f‖ ≤ (m:ℝ)⁻¹^8/4 →
      (m:ℝ)⁻¹^8/2 < (modeRead (meshBox a i) (meshBox a j) u y + f).re)
    {x : ℝ} (price : -S.C*(1+S.x)*(S.n:ℝ)^4 ≤ x)
    (rep : Tendsto (compensated S x T (fourColumns u y) z) atTop (𝓝 d)) :
    meshMargin S m ≤ d := by
  exact ge_of_tendsto rep (Eventually.of_forall
    (mesh_partial (t₀:=t₀) p h q o k c small short good pair valid price))

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.mesh_error
#print axioms XuGap.MagneticGrid.mesh_margin_pos
#print axioms XuGap.MagneticGrid.mesh_partial
#print axioms XuGap.MagneticGrid.mesh_lower
