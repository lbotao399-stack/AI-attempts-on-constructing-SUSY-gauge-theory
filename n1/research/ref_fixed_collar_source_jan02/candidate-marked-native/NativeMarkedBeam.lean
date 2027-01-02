import YM.CF.Scree.Tune
import PhysicalFineNormalRead
set_option autoImplicit false
noncomputable section
namespace YM.CF.Scree
open Function NormedSpace Filter Metric Lattice Wilson Laurent Finset Cube SU Fock Lat Spire Scroll MeasureTheory Mesa ProbabilityTheory Peaks Drapes Rush Precision Tree Push.SectorMeasure Next.SectorChange Tulip Jet Tap Laic Dial Paige Vault Pec Skye Pastry Cascade
open scoped Topology ContDiff BigOperators InnerProductSpace ComplexConjugate NNReal ENNReal Matrix MatrixOrder Kronecker Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
variable {m C B L:Side}{j:ℕ}{ho:Odd L.val}{Y:Pricing j L ho (Thread j)}{e u:ℝ}
variable {R:GramM (mid m B)}{P:Grasp Y B e}{A:Loom (mid m B)} {R':GramM (mid C B)}{A':Loom (mid C B)}{G:Ratio (mid m B) (mid C B)}{T:RG.StepData (More (mid m B)) (More (mid C B))}{q:Chi}{d:ℝ}{Q:Op Slot}

/-- Exactly the native `carrier`, except for the arbitrary supplied
fine density. All source geometry, couplings, and conditional gauge
law are held at their selected original values. -/
def markedCarrier (ρ : Orbit (mid C B)→Phys (mid C B))
    (F:Forest (ratio G)) (V:Orbit (mid m B)) (W:Orbit (mid C B)): Phys (mid m B) :=
  T.density R'.beta W.1 V.1 • scaleZ Q
    (fire (Thread j) G R'.J.M (unionP (seine G F q d (A' W) (A V),A V))
      (cartsL (switchG G).symm (ρ W)))
def markedIntegrated (ρ : Orbit (mid C B)→Phys (mid C B))
    (V:Orbit (mid m B))(W:Orbit (mid C B)): Phys (mid m B) :=
  (Fintype.card (Forest (ratio G)):ℝ)⁻¹ •
    ∑ F:Forest (ratio G), markedCarrier (R':=R') (A:=A) (A':=A') (G:=G) (T:=T) (q:=q) (d:=d) (Q:=Q) ρ F V W

def markedStove (ρ : Orbit (mid C B)→Phys (mid C B)) (V:Orbit (mid m B)) : Phys (mid m B) :=
  ∫ W, markedIntegrated (R':=R') (A:=A) (A':=A') (G:=G) (T:=T) (q:=q) (d:=d) (Q:=Q) ρ V W ∂city (mid C B)

/-- These are exactly the geometric/normalization fields of RelayZ
used by relay_v, excluding its unmarked out and fed assumptions. -/
structure MarkedRelay : Prop where
  wheel(v:Phys (mid m B)): beamZ _ (scaleZ Q v)=beamZ _ v
  shape:G.count=L
  mesh:T.ratio=ratio G
  size:P.roundZ ≤ (mid m B).val
  hot:0<e
  pays:T.IsKernel R'.beta group
  eligible(F:Forest (ratio G))(V:Orbit (mid m B))(W:Orbit (mid C B)): JointB G (seine G F q d (A' W) (A V),A V) e

-- The previous source already has these fields, and its pointwise
-- relay_v proof is valid for every ket, not only denZ.
variable (E : MarkedRelay (P:=P) (R':=R') (A:=A) (A':=A') (G:=G) (T:=T) (q:=q) (d:=d) (Q:=Q))

lemma marked_relay_v (ρ : Orbit (mid C B)→Phys (mid C B))
    (X:Orbit (mid m B))(W:Orbit (mid C B)) :
    beamL (mid m B) (markedIntegrated (R':=R') (A:=A) (A':=A') (G:=G) (T:=T) (q:=q) (d:=d) (Q:=Q) ρ X W) =
        T.density R'.beta W.1 X.1 • beamL (mid C B) (ρ W) := by
  let L' := ratio G
  letI : Nonempty (Forest L') := Tree.select L' (show Odd G.count.val from E.shape.symm ▸ ho)
  have hp : Fintype.card (Forest L')≠0 := Fintype.card_ne_zero
  have ht (F : Forest L') :
      beamL (mid m B) (markedCarrier (R':=R') (A:=A) (A':=A') (G:=G) (T:=T) (q:=q) (d:=d) (Q:=Q) ρ F X W)=
      T.density R'.beta W.1 X.1 • beamL _ (ρ W) := by
    rw [markedCarrier,map_smul]
    apply congrArg (fun z:ℂ=>T.density _ W.1 X.1 • z)
    rw [show beamL _ (scaleZ _ _)=_ from E.wheel _]
    change inner ℂ (mateK _) _=beamZ _ (ρ W)
    have hQ:=Spire.shuttle G E.shape E.size _ (E.eligible F X W) E.hot R'.J.M
    rw [show inner ℂ _ _=_ from hQ.2 (cartsL (switchG G).symm (ρ W))]
    exact Fock.sigh (switchG G).symm.toEmbedding _ (shelfG ..) _ _
  unfold markedIntegrated
  rw [map_smul,map_sum,sum_congr rfl (fun i _=>ht i),sum_const,card_univ]
  simp only [nsmul_eq_mul,Complex.real_smul,Complex.ofReal_natCast,Complex.ofReal_inv]
  rw [←mul_assoc,inv_mul_cancel₀,one_mul]
  exact_mod_cast hp

/-- Exact marked beam preservation for the same stochastic conditional
block kernel. Joint vector integrability is explicit so this does not
silently infer it from the unmarked RelayZ.fed. No new normalization or
probability law is introduced in the marked step. -/
theorem marked_balance (ρ : Orbit (mid C B)→Phys (mid C B))
    (hF : Integrable (fun z:Orbit (mid m B)×Orbit (mid C B)=>
      markedIntegrated (R':=R') (A:=A) (A':=A') (G:=G) (T:=T) (q:=q) (d:=d) (Q:=Q) ρ z.1 z.2)
      ((city (mid m B)).prod (city (mid C B)))) :
    (∫ X,beamZ (mid m B) (markedStove (R':=R') (A:=A) (A':=A') (G:=G) (T:=T) (q:=q) (d:=d) (Q:=Q) ρ X) ∂city (mid m B)) =
      ∫ W,beamZ (mid C B) (ρ W) ∂city (mid C B) := by
  let K:=beamL (mid m B)
  let F (z:Orbit (mid m B)×Orbit (mid C B)) :=
    markedIntegrated (R':=R') (A:=A) (A':=A') (G:=G) (T:=T) (q:=q) (d:=d) (Q:=Q) ρ z.1 z.2
  have hp : Integrable (fun x=>K (F x)) _ := K.integrable_comp hF
  change (∫ X,K (∫ W,F (X,W) ∂city _) ∂city _) = _
  calc
    _ = K (∫ X,(∫ W,F (X,W) ∂city _) ∂city _) := K.integral_comp_comm hF.integral_prod_left
    _ = ∫ z,K (F z) ∂(city _).prod (city _) := by rw [K.integral_comp_comm hF,integral_prod F hF]
    _ = ∫ W,(∫ X,K (F (X,W)) ∂city _) ∂city _ := integral_prod_symm _ hp
    _ = _ := by
      apply integral_congr_ae
      refine Eventually.of_forall fun W=>?_
      dsimp only [F,K]
      simp_rw [marked_relay_v E]
      rw [integral_smul_const]
      have hk := E.pays.integrable W.1
      rw [city,integral_prod]
      simp only [integral_const,probReal_univ,one_smul,E.pays.total,one_smul]
      · rfl
      · exact hk.comp_fst _

end YM.CF.Scree

namespace YM.CF.Scree
open Function NormedSpace Filter Metric Lattice Wilson Laurent Finset Cube SU Fock Lat Spire Scroll MeasureTheory Mesa ProbabilityTheory Peaks Drapes Rush Precision Tree Push.SectorMeasure Next.SectorChange Tulip Jet Tap Laic Dial Paige Vault Pec Skye Pastry Cascade
open scoped Topology ContDiff BigOperators InnerProductSpace ComplexConjugate NNReal ENNReal Matrix MatrixOrder Kronecker Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra

/-- The actual wave factor preserves the fixed reference beam for
any input ket. Its nonzero finite normalization follows from an
invertible one-particle exponential and the invariant reference line,
not from a physical propagator gap or an assumed uniform charge floor. -/
lemma marked_wheel (N : Side) (Q : Op SU.Slot) (x : Phys N) :
    beamZ N (scaleZ Q x)=beamZ N x := by
  let Z : Op (Single N) := -(Tap.plankP N Q)
  let W := exp Z
  let p := mateK N
  have hp := tickB N
  have hP : IsStarProjection (tickA N) := by rw [Spire.touchP];exact cutM_idp _
  letI : NormedAlgebra ℚ (Op (Single N)) := NormedAlgebra.restrictScalars ℚ ℂ (Op (Single N))
  have hcomm : Commute W (tickA N) := ((Commute.exp_right (y:=Z) ((Tap.plank_tick Q).neg_right))).symm
  let s := inner ℂ p (acts (quant W) p)
  have hfix : acts (lineOp (tickA N)) (acts (quant W) p)=acts (quant W) p := by
    rw [←act_mul,Dial.mull hcomm,act_mul,hp.1]
  have heig : acts (quant W) p=s • p := by
    rw [←hfix,Sea.scalar hP hp]
    rfl
  have hsn : s≠0 := by
    intro hs
    have hz : acts (quant W) p=0 := by rw [heig,hs,zero_smul]
    have h0 := congrArg (fun v=>acts (quant (exp (-Z))) v) hz
    rw [←act_mul,←quant_mul,show exp (-Z)*W=1 from by unfold W; rw [←NormedSpace.exp_add_of_commute ((Commute.refl Z).neg_left),neg_add_cancel,exp_zero],
      quant_one,act_one,act_zero] at h0
    have hh := hp.2
    rw [h0,norm_zero] at hh
    exact zero_ne_one hh
  have hw := Dial.steadyK heig hp
  have hread := Dial.presLine hP hcomm hp x heig
  unfold scaleZ beamZ
  change inner ℂ p (((skyGlow p W p)⁻¹:ℂ) • acts (quant W) x)=inner ℂ p x
  rw [hw,inner_smul_right,hread,smul_eq_mul,←mul_assoc,inv_mul_cancel₀ hsn,one_mul]

end YM.CF.Scree
