import ActualConnectedSpare

/-! Actual common signed normalization of the complete connected top
forcing. The physical propagation estimate and compensated lower bound
are explicit suppliers, not inferred from the finite support theorem. -/
namespace Step17Source.Occupied.ConnectedTop
noncomputable section
open scoped BigOperators
open XuGap.ActualNativeTorusWeight
variable (N : ℕ+)

theorem actual_normalized_connected_spare {I : Type*}
    (a δ η σ B P u floor : ℝ) (ha : 0<a) (hη : 0<η) (hσ : 0≤σ)
    (hB0 : 0≤B) (hP : 0≤P) (hfloor : 0<floor)
    (b : ℕ) (x y : Paper.Lattice N) (j : Fin 4)
    (hsep : δ≤|Paper.position a y j-Paper.position a x j|)
    (hx : |Paper.position a x j|≤a*(N.val:ℝ)/2-η)
    (hy : |Paper.position a y j|≤a*(N.val:ℝ)/2-η)
    (p : I→FineConnectedPath N b x y) (coeff : I→ℂ)
    (hweights : Summable (fun i=>‖coeff i‖*Real.exp (σ*((p i).cover.card:ℝ))))
    (hB : (∑' i,‖coeff i‖*Real.exp (σ*((p i).cover.card:ℝ)))≤B)
    (β : ℝ) (c : Paper.SU2→ℝ)
    (literal canonical : Paper.GaugeField (N*2) → Paper.Grassmann N)
    -- Same physical gauge history and same two literal unnormalized
    -- sources. These are the missing analytic propagation/lower inputs.
    (hprop : ‖Paper.latticeIntegral β c literal-Paper.latticeIntegral β c canonical‖ ≤
      Real.exp u*P*‖∑' i,coeff i‖)
    (hv : Real.exp u*floor≤‖Paper.latticeIntegral (N:=N) β c (fun _=>1)‖) :
    ‖Paper.expectation β c literal-Paper.expectation β c canonical‖≤
      (P*B/floor)*Real.exp (-σ*(2*min δ (2*η)/(a*(2*(b:ℝ)+1)))) := by
  have hs := (actual_connected_spare_bound N a δ η σ B ha hη hσ b x y j hsep hx hy p coeff hweights hB).2
  let d := -σ*(2*min δ (2*η)/(a*(2*(b:ℝ)+1)))
  let Z := Paper.latticeIntegral (N:=N) β c (fun _=>1)
  have hnum : ‖Paper.latticeIntegral β c literal - Paper.latticeIntegral β c canonical‖ ≤
      Real.exp u*P*(B*Real.exp d) :=
    hprop.trans (mul_le_mul_of_nonneg_left hs (by positivity))
  change Real.exp u*floor≤‖Z‖ at hv
  unfold Paper.expectation
  rw [←sub_div,norm_div]
  change _/‖Z‖ ≤ _
  calc
    _/‖Z‖ ≤ (Real.exp u*P*(B*Real.exp d))/‖Z‖ :=
      div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ (Real.exp u*P*(B*Real.exp d))/(Real.exp u*floor) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hv
    _ = _ := by
      change (Real.exp u*P*(B*Real.exp d))/(Real.exp u*floor)=(P*B/floor)*Real.exp d
      field_simp [Real.exp_ne_zero,hfloor.ne']

end
end Step17Source.Occupied.ConnectedTop

#print axioms Step17Source.Occupied.ConnectedTop.actual_normalized_connected_spare
