import ActualFineClippedDerivativeBudget

/-! Genuine COMPLETE fine read lists, now for arbitrary ambient matrix
arrays, not inferred from agreement merely on SU2. The donor's Strict
calculus is group-agnostic; use it on actual raw hopping and its star.
This yields a masked-direction identity for the full Frechet jets. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Step18Aux.LocalHeat.Derivative
open Paper Matrix YM.CF YM.CF.Lat
open LocalHeat.Radial
open Step18Aux.LocalHeat.Mark (fineFirst)
open scoped BigOperators Matrix.Norms.L2Operator ContDiff Classical
attribute [local instance] YM.CF.opCStarAlgebra
variable {N:ℕ+}

theorem rawHopping_strict (cut:Paper.Lattice N) (i:Fin 4) :
    Strict (fun U:RawGauge N=>rawHopping cut U i) 1 := by
  constructor
  · rintro U ⟨x,a⟩ ⟨y,b⟩ h
    have he : x+unitStep i≠y := fun hy=>not_lt_of_ge (oneTouch x i)
      (show 1 < YM.Lattice.separation x (x+unitStep i) by rw [hy]; exact h)
    simp only [rawHopping,Matrix.of_apply,if_neg he]
  · rintro ⟨x,a⟩ ⟨y,b⟩ U V h
    have he := h ((x,i):YM.Lattice.Edge _) (show x∈within x 1 by simp [within]) (oneTouch x i)
    simp only [rawHopping,Matrix.of_apply,he]

theorem rawHopping_star_strict (cut:Paper.Lattice N) (i:Fin 4) :
    Strict (fun U:RawGauge N=>star (rawHopping cut U i)) 1 := by
  constructor
  · rintro U x y h
    rw [YM.Lattice.separation_comm] at h
    simp [(rawHopping_strict cut i).stops U y x h]
  · rintro ⟨x,a⟩ ⟨y,b⟩ U V h
    simp only [Matrix.star_apply,rawHopping,Matrix.of_apply]
    split <;> rename_i e
    · have hh : (y+unitStep i:Paper.Lattice N)=x := e
      have hi := h ((y,i):YM.Lattice.Edge _) (show YM.Lattice.separation x y≤1 from
        hh ▸ (YM.Lattice.separation_comm y (y+unitStep i) ▸ oneTouch y i))
        (show y+unitStep i∈within x 1 by simp [hh,within])
      rw [hi]
    · rfl

theorem rawSpin_strict (A:Matrix (Fin 4) (Fin 4) ℂ) :
    Strict (fun _ : RawGauge N=>onSpin (N:=N) A) 0 := by
  constructor
  · intro U p q h
    have he:p.1≠q.1 := by rintro he; rw [he,YM.Lattice.separation_self] at h; omega
    simp [onSpin,he]
  · intro p q U V _; rfl

theorem rawH_strict (cut:Paper.Lattice N) :
    Strict (fun U:RawGauge N=>rawH cut U) 1 := by
  have ht (i:Fin 4) :=
    ((Strict.unit (K:=Matrix (Fin 2) (Fin 2) ℂ) (N:=N) (n:=Fin 3) 1).sb
      (((rawHopping_strict cut i).plus (rawHopping_star_strict cut i)).scale (1/2))).plus
        (show Strict (fun U:RawGauge N=>onSpin (gamma i)*
          ((1/2:ℝ)•(rawHopping cut U i-star (rawHopping cut U i)))) 1 from
          by simpa only [zero_add] using
            (rawSpin_strict (N:=N) (gamma i)).times
              (((rawHopping_strict cut i).sb (rawHopping_star_strict cut i)).scale (1/2)))
  have h := (rawSpin_strict (N:=N) gammaFive).times
    ((Strict.unit (K:=Matrix (Fin 2) (Fin 2) ℂ) (N:=N) (n:=Fin 3) 1).minus.plus
      (Strict.collection Finset.univ _ (fun i _=>ht i)))
  simpa only [rawH,zero_add] using h

theorem rawSlackPower_strict (cut:Paper.Lattice N) (k:ℕ) :
    Strict (fun U:RawGauge N=>slack (rawH cut U)^k) (k*2) := by
  have h:Strict (fun U:RawGauge N=>slack (rawH cut U)) 2 := by
    simpa only [slack,mul_one] using (Strict.unit (K:=Matrix (Fin 2) (Fin 2) ℂ) (N:=N) (n:=Fin 3) 2).sb
      (((rawH_strict cut).powers 2).scale (1/256))
  exact h.powers k

/-- All ambient raw fields, even nonunitary and arbitrarily large, read
the same literal two fine constituents of every relevant coarse link.
No density of SU2 in all raw matrices is assumed (it is false). -/
theorem rawFineClippedBlock_read_agree (cut:Paper.Lattice N) (k:ℕ) (x y:Paper.Lattice N)
    (U V:RawFine N) (hUV:∀ f∈fineReadSet x y k,U f=V f) :
    rawFineClippedBlock cut k x y U=rawFineClippedBlock cut k x y V := by
  have hs : YM.Lattice.Agrees (within x (k*2)) (finePolar U U) (finePolar V V) := by
    intro e he hf
    have he':e.1∈readBall x y k := Or.inl (by
      change Paper.distance x e.1≤2*k+2
      change Paper.distance x e.1≤k*2 at he
      omega)
    have hf':e.1+unitStep e.2∈readBall x y k := Or.inl (by
      change Paper.distance x (e.1+unitStep e.2)≤2*k+2
      change Paper.distance x (e.1+unitStep e.2)≤k*2 at hf
      omega)
    change U (fineFirst e)*U (fineSecond e)=V (fineFirst e)*V (fineSecond e)
    rw [hUV _ ⟨e,he',hf',Or.inl rfl⟩,hUV _ ⟨e,he',hf',Or.inr rfl⟩]
  have he : siteBlock (slack (rawH cut (finePolar U U))^k) x y =
      siteBlock (slack (rawH cut (finePolar V V))^k) x y := by
    ext p q
    change (slack (rawH cut (finePolar U U))^k) (x,p) (y,q) =
      (slack (rawH cut (finePolar V V))^k) (x,p) (y,q)
    exact (rawSlackPower_strict cut k).localU (x,p) (y,q) _ _ hs
  unfold rawFineClippedBlock rawFineUnclippedBlock rawFineSlackPower rawFineSlack rawFineH
  rw [he]

theorem rawFineClippedBlock_stops (cut:Paper.Lattice N) (k:ℕ) (x y:Paper.Lattice N)
    (U:RawFine N) (h:2*k<Paper.distance x y) : rawFineClippedBlock cut k x y U=0 := by
  unfold rawFineClippedBlock rawFineUnclippedBlock rawFineSlackPower rawFineSlack rawFineH
  have he : siteBlock (slack (rawH cut (finePolar U U))^k) x y=0 := by
    ext p q
    exact (rawSlackPower_strict cut k).stops _ (x,p) (y,q)
      (by change k*2<Paper.distance x y; omega)
  rw [he,radialTrunc_zero]

/-- Restriction to the true finite read set, zero on unused ambient
directions. Its sup-norm cost is ≤1, uniformly in volume. -/
def fineReadMask (x y:Paper.Lattice N) (k:ℕ) : RawFine N→L[ℝ] RawFine N :=
  LinearMap.toContinuousLinearMap {
    toFun:=fun V f=>if f∈fineReadSet x y k then V f else 0
    map_add':=by intro V W; funext f; by_cases h : f ∈ fineReadSet x y k <;> simp [h]
    map_smul':=by intro r V; funext f; by_cases h : f ∈ fineReadSet x y k <;> simp [h] }

theorem fineReadMask_apply (x y:Paper.Lattice N) (k:ℕ) (V:RawFine N)
    (f:Paper.Lattice (N*2)×Fin 4) : fineReadMask x y k V f=if f∈fineReadSet x y k then V f else 0 := rfl

theorem fineReadMask_norm (x y:Paper.Lattice N) (k:ℕ) (V:RawFine N) :
    ‖fineReadMask x y k V‖≤‖V‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg V)).mpr
  intro f
  rw [fineReadMask_apply]
  split
  · exact norm_le_pi_norm V f
  · simpa only [norm_zero] using norm_nonneg V

/-- Each mixed ambient derivative depends solely on the true fine read
mask of EACH direction separately. Apply the identity with an actual
SU2 base without evaluating bounds at a nonphysical masked base. -/
theorem rawFineClippedBlock_jet_mask (cut:Paper.Lattice N) (k:ℕ) (x y:Paper.Lattice N)
    (U:RawFine N) (m:ℕ) (V:Fin m→RawFine N) :
    iteratedFDeriv ℝ m (rawFineClippedBlock cut k x y) U V =
      iteratedFDeriv ℝ m (rawFineClippedBlock cut k x y) U (fun j=>fineReadMask x y k (V j)) := by
  let F := rawFineClippedBlock cut k x y
  let P := fineReadMask x y k
  let G := fun W:RawFine N=>F (U+W)
  have he:G=G ∘ P := by
    funext W
    apply rawFineClippedBlock_read_agree
    intro f hf
    change U f+W f=U f+P W f
    rw [fineReadMask_apply,if_pos hf]
  have hG:ContDiff ℝ ∞ G := (rawFineClippedBlock_contDiff cut k x y).comp (contDiff_const.add contDiff_id)
  have hD:=congrArg (fun f:RawFine N→SiteBlock=>iteratedFDeriv ℝ m f 0 V) he
  rw [P.iteratedFDeriv_comp_right hG 0
    (show (m:ℕ∞ω)≤∞ from ENat.natCast_le_of_coe_top_le_withTop le_rfl _)] at hD
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,map_zero] at hD
  change iteratedFDeriv ℝ m (fun W=>F (U+W)) 0 V =
    iteratedFDeriv ℝ m (fun W=>F (U+W)) 0 (fun j=>P (V j)) at hD
  rw [iteratedFDeriv_comp_add_left,add_zero] at hD
  exact hD

theorem actual_clipped_read_direction_budget (k:ℕ) : ∃ M:ℝ,0≤M ∧
    ∀ (N:ℕ+) (cut x y:Paper.Lattice N) (U:GaugeField (N*2))
      (m:ℕ),m≤6→∀ V:Fin m→RawFine N,
    hsNorm ((iteratedFDeriv ℝ m (rawFineClippedBlock cut k x y) (embedRaw U)) V)≤
      12*((m.factorial:ℝ)*M*(blockInnerCost k)^m)*∏ j,‖fineReadMask x y k (V j)‖ := by
  obtain ⟨M,hM,h⟩:=actual_clipped_ambient_direction_budget k
  refine ⟨M,hM,?_⟩
  intro N cut x y U m hm V
  rw [rawFineClippedBlock_jet_mask]
  exact h N cut x y U m hm _

/-- One direction supported entirely outside the actual read set kills
the full mixed derivative, even with repetitions among the others. -/
theorem rawFineClippedBlock_unread_direction_zero (cut:Paper.Lattice N) (k:ℕ) (x y:Paper.Lattice N)
    (U:RawFine N) (m:ℕ) (V:Fin m→RawFine N) (j:Fin m)
    (h:∀ f∈fineReadSet x y k,V j f=0) :
    iteratedFDeriv ℝ m (rawFineClippedBlock cut k x y) U V=0 := by
  rw [rawFineClippedBlock_jet_mask]
  have hz:fineReadMask x y k (V j)=0 := by
    funext f
    rw [fineReadMask_apply]
    split <;>rename_i hh
    · exact h f hh
    · rfl
  exact (iteratedFDeriv ℝ m (rawFineClippedBlock cut k x y) U).map_coord_zero j hz

#print axioms rawH_strict
#print axioms rawSlackPower_strict
#print axioms rawFineClippedBlock_read_agree
#print axioms rawFineClippedBlock_stops
#print axioms fineReadMask_norm
#print axioms rawFineClippedBlock_jet_mask
#print axioms actual_clipped_read_direction_budget
#print axioms rawFineClippedBlock_unread_direction_zero
end Step18Aux.LocalHeat.Derivative
