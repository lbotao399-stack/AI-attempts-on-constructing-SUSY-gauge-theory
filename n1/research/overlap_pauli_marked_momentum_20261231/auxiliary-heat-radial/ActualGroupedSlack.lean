import ActualRadialBlock
import ActualFineMarkGeometry
import Paper.Wilson

/-! Literal Heat/rotation §2 grouped power of the ACTUAL Wilson slack,
including arbitrary SU2 link arrays. The radial cutoff is applied to
each complete fixed spin-color block, after summing all its paths.
The physical support statement includes its closed boundary. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Step18Aux.LocalHeat.Radial
open Paper Matrix YM.CF YM.CF.Lat
open scoped BigOperators Matrix.Norms.L2Operator
attribute [local instance] YM.CF.opCStarAlgebra
variable {N:ℕ+}

def innerRadiusSq (k:ℕ) : ℝ := 12*rho^(2*k)

theorem innerRadiusSq_pos (k:ℕ) : 0 < innerRadiusSq k := by
  unfold innerRadiusSq
  exact mul_pos (by norm_num) (pow_pos rho_pos _)

def clippedSlackBlock (cut:Paper.Lattice N) (U:GaugeField N) (k:ℕ)
    (x y:Paper.Lattice N) : SiteBlock :=
  radialTrunc (innerRadiusSq k) (siteBlock (slack (actualH cut U)^k) x y)

def clippedSlackPower (cut:Paper.Lattice N) (U:GaugeField N) (k:ℕ) : FieldOp N :=
  assemble (clippedSlackBlock cut U k)

theorem clippedSlackBlock_regular_eq (cut:Paper.Lattice N) (U:GaugeField N) (h:Regular U) (k:ℕ)
    (x y:Paper.Lattice N) :
    clippedSlackBlock cut U k x y=siteBlock (slack (actualH cut U)^k) x y := by
  unfold clippedSlackBlock
  apply radialTrunc_eq (innerRadiusSq_pos k)
  have hB:=siteBlock_hsSq_le (slack (actualH cut U)^k) x y
  have hnorm : ‖slack (actualH cut U)^k‖≤rho^k :=
    (norm_pow_le ..).trans (pow_le_pow_left₀ (norm_nonneg _) (actual_safe cut U h).good _)
  apply hB.trans
  unfold innerRadiusSq
  rw [show 2*k=k*2 by omega,pow_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm _) (by norm_num)

theorem clippedSlackPower_regular_eq (cut:Paper.Lattice N) (U:GaugeField N) (h:Regular U) (k:ℕ) :
    clippedSlackPower cut U k=slack (actualH cut U)^k := by
  ext p q
  change clippedSlackBlock cut U k p.1 q.1 p.2 q.2=(slack (actualH cut U)^k) p q
  rw [clippedSlackBlock_regular_eq cut U h k]
  rfl

/-- Original nonzero-weight support and its closure. The owner's
Regular is a closed plaquette condition, so the exact cutoff identity
does not lose actual collar boundary points. -/
theorem closed_weight_support_regular (β:ℝ) {c:SU2→ℝ} (hc:IsCutoff c)
    (U:GaugeField (N*2))
    (hU:U∈closure {V:GaugeField (N*2)|wilsonWeight β c V≠0}) :
    Regular (fermionLinks U) := by
  have hclosed : IsClosed {V:GaugeField (N*2)|Regular (fermionLinks V)} :=
    Paper.regular_closed.preimage Paper.links_continuous
  exact closure_minimal (fun V hV=>(wilsonFamily N β hc).regular V hV) hclosed hU

theorem clippedSlackPower_closed_support_eq (β:ℝ) {c:SU2→ℝ} (hc:IsCutoff c)
    (cut:Paper.Lattice N) (U:GaugeField (N*2))
    (hU:U∈closure {V:GaugeField (N*2)|wilsonWeight β c V≠0}) (k:ℕ) :
    clippedSlackPower cut (fermionLinks U) k=slack (actualH cut (fermionLinks U))^k :=
  clippedSlackPower_regular_eq cut _ (closed_weight_support_regular β hc U hU) k

/-- The literal target HS bound on every array, including no admissible
completion. It is per 12×12 block, independently of N. -/
theorem clippedSlackBlock_global_bound (cut:Paper.Lattice N) (U:GaugeField N) (k:ℕ)
    (x y:Paper.Lattice N) :
    hsNorm (clippedSlackBlock cut U k x y)≤2*Real.sqrt 12*rho^k := by
  have h := radialTrunc_hsNorm_le (innerRadiusSq_pos k) (siteBlock (slack (actualH cut U)^k) x y)
  unfold clippedSlackBlock
  apply h.trans
  unfold innerRadiusSq
  rw [show 2*k=k*2 by omega,pow_mul,Real.sqrt_mul (by norm_num : (0:ℝ)≤12),Real.sqrt_sq (pow_nonneg rho_pos.le _)]
  ring_nf
  exact le_rfl

/-- Strict propagation and true local read dependence on EVERY array
come from the original Wilson frame, before the radial clipping. -/
theorem actualSlackPower_strict (cut:Paper.Lattice N) (k:ℕ) :
    Strict (fun U:GaugeField N=>slack (actualH cut U)^k) (k*2) := by
  have hr := Hlocal Paper.adjointHom cut
  have hs : Strict (fun V=>slack (frame Paper.adjointHom V cut).H) 2 := by
    have he := (Strict.unit _).sb ((hr.powers 2).scale (1/256))
    rw [mul_one] at he
    exact he
  simpa only [actualH,Paper.hermitian_is] using hs.powers k

theorem clippedSlackBlock_stops (cut:Paper.Lattice N) (U:GaugeField N) (k:ℕ)
    (x y:Paper.Lattice N) (h:2*k<Paper.distance x y) :
    clippedSlackBlock cut U k x y=0 := by
  have he : siteBlock (slack (actualH cut U)^k) x y=0 := by
    ext p q
    change (slack (actualH cut U)^k) (x,p) (y,q)=0
    exact (actualSlackPower_strict cut k).stops U (x,p) (y,q) (by change k*2<Paper.distance x y; omega)
  unfold clippedSlackBlock
  rw [he,radialTrunc_zero]

/-- Source's complete read region (two endpoint balls, with a halo of
two). All reads of the grouped block are retained, even clipped cells. -/
def readBall (x y:Paper.Lattice N) (k:ℕ) : Set (Paper.Lattice N) :=
  within x (2*k+2) ∪ within y (2*k+2)

theorem clippedSlackBlock_read_agree (cut:Paper.Lattice N) (U V:GaugeField N) (k:ℕ)
    (x y:Paper.Lattice N)
    (hUV:YM.Lattice.Agrees (readBall x y k) U V) :
    clippedSlackBlock cut U k x y=clippedSlackBlock cut V k x y := by
  have hs : YM.Lattice.Agrees (within x (k*2)) U V := by
    intro e he hf
    apply hUV e
    · apply Or.inl
      change Paper.distance x e.1≤2*k+2
      change Paper.distance x e.1≤k*2 at he
      omega
    · apply Or.inl
      change Paper.distance x (e.1+YM.Lattice.step e.2)≤2*k+2
      change Paper.distance x (e.1+YM.Lattice.step e.2)≤k*2 at hf
      omega
  have hb : siteBlock (slack (actualH cut U)^k) x y=siteBlock (slack (actualH cut V)^k) x y := by
    ext p q
    exact (actualSlackPower_strict cut k).localU (x,p) (y,q) U V hs
  unfold clippedSlackBlock
  rw [hb]

open Step18Aux.LocalHeat.Mark (fineFirst)
def fineSecond (e:Paper.Lattice N×Fin 4) : Paper.Lattice (N*2)×Fin 4 :=
  (fineSite e.1+unitStep e.2,e.2)

/-- Exact finite set of fine links read by all coarse edges wholly
inside the retained source read region. Both actual constituents of
each such hard-two transporter are recorded. -/
def fineReadSet (x y:Paper.Lattice N) (k:ℕ) : Set (Paper.Lattice (N*2)×Fin 4) :=
  {f | ∃ e:Paper.Lattice N×Fin 4,e.1∈readBall x y k ∧
    e.1+unitStep e.2∈readBall x y k ∧ (f=fineFirst e ∨ f=fineSecond e)}

theorem fineReadSet_finite (x y:Paper.Lattice N) (k:ℕ) : (fineReadSet x y k).Finite :=
  Set.toFinite _

theorem clippedSlackBlock_actual_fine_reads (cut:Paper.Lattice N) (U V:GaugeField (N*2)) (k:ℕ)
    (x y:Paper.Lattice N)
    (hUV:∀ f∈fineReadSet x y k,U f=V f) :
    clippedSlackBlock cut (fermionLinks U) k x y=
      clippedSlackBlock cut (fermionLinks V) k x y := by
  apply clippedSlackBlock_read_agree
  intro e he hf
  have hf' : e.1+unitStep e.2∈readBall x y k := hf
  change U (fineFirst e)*U (fineSecond e)=V (fineFirst e)*V (fineSecond e)
  rw [hUV _ ⟨e,he,hf',Or.inl rfl⟩,hUV _ ⟨e,he,hf',Or.inr rfl⟩]

theorem actualSlackPower_selfadjoint (cut:Paper.Lattice N) (U:GaugeField N) (k:ℕ) :
    IsSelfAdjoint (slack (actualH cut U)^k) := by
  have hH : IsSelfAdjoint (actualH cut U) := by
    unfold actualH
    rw [←Paper.hermitian_is]
    exact (frame Paper.adjointHom U cut).selfadjoint
  have hs : IsSelfAdjoint (slack (actualH cut U)) := by
    unfold slack
    change star ((1:FieldOp N)-(1/256:ℝ)•actualH cut U^2)=_
    rw [star_sub,star_one,StarModule.star_smul,star_pow,hH.star_eq]
    rfl
  exact hs.pow k

theorem clippedSlackBlock_star (cut:Paper.Lattice N) (U:GaugeField N) (k:ℕ)
    (x y:Paper.Lattice N) :
    clippedSlackBlock cut U k x y=star (clippedSlackBlock cut U k y x) := by
  unfold clippedSlackBlock
  rw [←radialTrunc_star,←siteBlock_star,(actualSlackPower_selfadjoint cut U k).star_eq]

theorem clippedSlackPower_selfadjoint (cut:Paper.Lattice N) (U:GaugeField N) (k:ℕ) :
    IsSelfAdjoint (clippedSlackPower cut U k) := by
  change star (clippedSlackPower cut U k)=clippedSlackPower cut U k
  ext p q
  change star (clippedSlackBlock cut U k q.1 p.1 q.2 p.2)=clippedSlackBlock cut U k p.1 q.1 p.2 q.2
  have h:=congrArg (fun B:SiteBlock=>B p.2 q.2) (clippedSlackBlock_star cut U k p.1 q.1)
  exact h.symm

#print axioms clippedSlackPower_regular_eq
#print axioms closed_weight_support_regular
#print axioms clippedSlackPower_closed_support_eq
#print axioms clippedSlackBlock_global_bound
#print axioms actualSlackPower_strict
#print axioms clippedSlackBlock_stops
#print axioms clippedSlackBlock_read_agree
#print axioms fineReadSet_finite
#print axioms clippedSlackBlock_actual_fine_reads
#print axioms clippedSlackPower_selfadjoint
end Step18Aux.LocalHeat.Radial
