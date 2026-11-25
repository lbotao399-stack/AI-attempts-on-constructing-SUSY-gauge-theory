-- SPDX-License-Identifier: Apache-2.0
import OctoberBareRegulatorOrders
set_option autoImplicit false
noncomputable section
namespace OctoberRecovery.Stationary
open YM YM.Bloch YM.Lattice YM.Wilson YM.RG YM.Precision YM.Exterior YM.Stationary YM.Laurent
open scoped BigOperators

private theorem embed_price (J v C : ℝ) : 4*(4*J*(v*C))*J = v*(16*J^2*C) := by ring

private theorem four_embeddings (J v C : ℝ) :
    ((List.finRange 4).map (fun _ => v*(16*J^2*C))).sum = v*(64*J^2*C) := by
  simp
  ring

private theorem budget_projection (V D u : ℝ) (v : 0 ≤ V) :
    ‖((1/2:ℝ):ℂ)‖ * (V*u^2) + D*u^2 ≤ (1+V+D)*u^2 := by
  have hh : ‖((1/2:ℝ):ℂ)‖ ≤ 1 := by norm_num
  calc
    _ ≤ 1*(V*u^2) + D*u^2 := by gcongr
    _ ≤ _ := by nlinarith only [sq_nonneg u]

private theorem fourth_price (K μ : ℝ) : K*((μ^2)⁻¹)^2 = K/μ^4 := by
  rw [inv_pow,← pow_mul,div_eq_mul_inv]

set_option maxHeartbeats 800000 in
/-- On a linear mass-dependent strip the Wilson determinant with two field insertions
has height at most a fixed constant times the inverse fourth power of the mass. -/
theorem bare_two_leg_strip {G : Gauge} {H : Jar G} {σ A : ℝ}
    (hσ : 0 < σ) (fees : H.fees σ A) (bare : H.grey) :
    ∃ b K : ℝ, 0 < b ∧ 0 < K ∧ ∀ μ : ℝ, 0 < μ → μ ≤ 1 → ∀ i j,
      Firm (b*μ) (K/μ^4) (starTrack (amena μ G H.cast i j)) := by
  obtain ⟨M,hm⟩ := basic_vertex_charges (F:=matina G) hσ matina_green
  obtain ⟨W,hw⟩ := basic_vertex_charges hσ fees.live
  let Q := ∑ i : Axis, vflux (dasher G i)
  let J := (1:ℝ)+|M|+|W|+Q
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun _ _ => flux_nonneg _
  have j : 0 ≤ J := by dsimp [J]; positivity
  have jm : M ≤ J := by dsimp [J]; linarith [le_abs_self M,abs_nonneg W]
  have jw : W ≤ J := by dsimp [J]; linarith [le_abs_self W,abs_nonneg M]
  have jq : Q ≤ J := by dsimp [J]; linarith [abs_nonneg W,abs_nonneg M]
  let R := 4*J*J
  let P := R+1
  let T := 2+4*P+16*P^2
  let triple (a : ℝ) := 4*(4*a*a)*a
  let C := triple (triple T)
  let Cv := 64*J^2*C
  let V := J+R+Cv
  let D := R+C
  let price (d : ℕ) (a : ℝ) := (d:ℝ)*(2048*a+2048^2*a^2)
  let Vfee := price (Fintype.card (Loc G 1)) V
  let Dfee := price (Fintype.card (Loc G 0)) D
  have r : 0 ≤ R := by dsimp [R]; positivity
  have p : 0 ≤ P := by dsimp [P]; positivity
  have t : 0 ≤ T := by dsimp [T]; positivity
  have ct (a : ℝ) (ha : 0 ≤ a) : 0 ≤ triple a := by dsimp [triple]; positivity
  have c : 0 ≤ C := ct _ (ct _ t)
  have cv : 0 ≤ Cv := by dsimp [Cv]; positivity
  have v : 0 ≤ V := by dsimp [V]; positivity
  have d : 0 ≤ D := by dsimp [D]; positivity
  have vf : 0 ≤ Vfee := by dsimp only [Vfee,price]; positivity
  have df : 0 ≤ Dfee := by dsimp only [Dfee,price]; positivity
  let δ := min (σ/4) ((1:ℝ)/2^30)
  have ds : 0 < δ := lt_min (by positivity) (by norm_num)
  refine ⟨δ/2,1+Vfee+Dfee,by positivity,by positivity,?_⟩
  intro μ hμ small
  let u := (μ^2)⁻¹
  have hμ2 : μ^2 ≤ 1 := by nlinarith only [small, mul_le_mul_of_nonneg_left small hμ.le]
  have hu : 1 ≤ u := (one_le_inv₀ (sq_pos_of_pos hμ)).2 hμ2
  have hu0 : 0 ≤ u := zero_le_one.trans hu
  have cancel : μ^2*u=1 := mul_inv_cancel₀ (ne_of_gt (sq_pos_of_pos hμ))
  let η := δ*μ
  have hs : 0 < η := mul_pos ds hμ
  have short : η ≤ σ/4 := (mul_le_of_le_one_right ds.le small).trans (min_le_left ..)
  have tube : η ≤ μ/2^30 := calc
    _ ≤ ((1:ℝ)/2^30)*μ := mul_le_mul_of_nonneg_right (min_le_right ..) hμ.le
    _ = _ := by ring
  obtain ⟨raw,vec,ghost⟩ := bare_complex_freezers hσ fees bare hμ small (short.trans (by linarith only [hσ])) tube
  have mat := hm.mono short jm
  have wil := hw.mono short jw
  have adj : Charges (Slab.basic _) (Slab.basic _) (matina G).rear η J := by
    simpa only [slide_basic] using mat.rear
  have quarryBound : Charges (Slab.basic _) (Slab.basic _) (quarry G) η R := adj.pay mat hs
  have mass : Charges (Slab.basic _) (Slab.basic _) (Film.cardF (ι:=Fslot G)
      (fun _ : Momentum => ((μ^2:ℝ):ℂ) • (1:CompM (Foot G) (Foot G)))) η 1 := by
    apply Charges.current (Poster.web _) zero_le_one
    intro q hq
    apply basic_serial
    rw [flux_cost,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
    exact (mul_le_of_le_one_right (sq_nonneg _) flux_one).trans hμ2
  have cin : Charges (Slab.basic _) (Slab.basic _) (cinder G μ) η P := quarryBound.plus mass
  have chertBound : VertexOrders (chert G μ) η T (T*u) (T*u^2) :=
    VertexOrders.regulated_inverse p (sq_nonneg _) hu cancel cin (by simpa only [div_eq_mul_inv] using raw)
  have base := VertexOrders.triple_orders (ct _ t) hu0 (VertexOrders.triple_orders t hu0 chertBound)
  have chiselBound : VertexOrders (chisel G μ) η (μ^2*C) ((μ^2*C)*u) ((μ^2*C)*u^2) :=
    VertexOrders.realweight_orders (sq_nonneg _) base
  have dsFilm (i : Axis) : Charges (Slab.basic _) (Slab.basic _)
      (Film.cardF (ι:=Fslot G) (fun _ : Momentum => dasher G i)) η J := by
    apply Charges.current (Poster.web _) j
    intro q hq
    apply basic_serial
    apply le_trans _ jq
    exact Finset.single_le_sum (fun l _ => flux_nonneg (dasher G l)) (Finset.mem_univ i)
  have stonyBound (i : Axis) : VertexOrders (stony G μ i) η (μ^2*(16*J^2*C))
      ((μ^2*(16*J^2*C))*u) ((μ^2*(16*J^2*C))*u^2) := by
    have ad : Charges (Slab.basic _) (Slab.basic _)
        (Film.cardF (ι:=Fslot G) (fun _ : Momentum => dasher G i)).rear η J := by
      simpa only [slide_basic] using (dsFilm i).rear
    have first := VertexOrders.homogeneous_pay j (mul_nonneg (sq_nonneg _) c) hu0
      (VertexOrders.homogeneous_of_same j hu ad) chiselBound
    have both := VertexOrders.homogeneous_pay (by positivity) j hu0 first
      (VertexOrders.homogeneous_of_same j hu (dsFilm i))
    have eq := embed_price J (μ^2) C
    rwa [eq] at both
  have graniteBound : VertexOrders (graniteF G μ) η (μ^2*Cv) ((μ^2*Cv)*u) ((μ^2*Cv)*u^2) := by
    have y := VertexOrders.homogeneous_chore (List.finRange 4) (fun _ => μ^2*(16*J^2*C))
      (fun i _ => stonyBound i)
    have total : ((List.finRange 4).map (fun _ => μ^2*(16*J^2*C))).sum = μ^2*Cv :=
      four_embeddings J (μ^2) C
    rwa [total] at y
  have vg : Charges (Slab.basic _) (Slab.basic _) (granary G H.cast) η (J+R) := wil.plus (mat.pay adj hs)
  have massBound : VertexOrders (massif G μ H.cast) η V V (V*u) :=
    VertexOrders.reference_with_regulator (add_nonneg j r) cv hμ2 hu cancel vg graniteBound
  have corBound : VertexOrders (coring G μ) η D D (D*u) :=
    VertexOrders.reference_with_regulator r c hμ2 hu cancel quarryBound chiselBound
  intro i l
  have vector := VertexOrders.figure_two_legs hs massBound
    (by simpa only [u,div_eq_mul_inv,show (2:ℝ)^11=2048 by norm_num] using vec) i l
  have scalar := VertexOrders.figure_two_legs hs corBound
    (by simpa only [u,div_eq_mul_inv,show (2:ℝ)^11=2048 by norm_num] using ghost) i l
  rw [show δ/2*μ=η/2 by dsimp [η]; ring]
  apply (((Firm.const (by positivity : 0 < η/2) ((↑(1/2:ℝ)):ℂ)).mul vector).sub scalar).mono
    (by positivity) le_rfl
  change ‖((1/2:ℝ):ℂ)‖ * (Vfee*u^2) + Dfee*u^2 ≤ _
  exact (budget_projection Vfee Dfee u vf).trans_eq (fourth_price _ μ)

end OctoberRecovery.Stationary
#print axioms OctoberRecovery.Stationary.bare_two_leg_strip
