import YM.CF.Pyx.Pull
import YM.CF.Bloom.Flux
import YM.CF.Vp929.Stage.Real
import YM.CF.Buffered.Mark

/-! Actual same-law finite linear marked vector recursion. Source candidate.
No marked vector is required to be an unmarked GramM or admitted Bon. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 24000
noncomputable section

namespace YM.CF.Pyx
open Function NormedSpace Filter Metric Lattice Wilson Laurent Finset MeasureTheory Mesa ProbabilityTheory Peaks Drapes Rush Precision Tree Push.SectorMeasure Next.SectorChange Tulip Jet Tap Laic Dial Paige Vault Pec Skye Pastry Cascade
open scoped Topology ContDiff BigOperators InnerProductSpace ComplexConjugate NNReal ENNReal Matrix MatrixOrder Kronecker Matrix.Norms.L2Operator Classical
attribute [local instance] opCStarAlgebra
open Girt Scree Scroll Tree Broc
open Work.F05

variable {M C B L : Side} {j : ℕ} {ho : Odd L.val}
  {Y : Pricing j L ho (Thread j)} {e : ℝ} {P : Grasp Y B e}
variable {G : Ratio (mid M B) (mid C B)} {R : GramM (mid C B)}
  {F₁ : Loom (mid M B)} {F₂ : Loom (mid C B)} {q : Chi} {u : ℝ}
variable (X : BaseL P G R F₁ F₂ q u)
  (T : RG.StepData (Domain M B) (Domain C B))
  (p : T.ratio=ratio G) (t : T.patch.Branches T.kernel SU.group)
  (Q : Haro.SpaceM)
  (W : Orbit (mid C B) → Phys (mid C B))

/-- Literal actual transfer on a marked input. Only denZ's linear
argument is replaced; its fitted chart/geometry/beta stays fixed. -/
def actualMarkedCarrierJan02 (D : Forest (ratio G))
    (x : Orbit (mid M B)) (y : Orbit (mid C B)) : Phys (mid M B) :=
  scaleW (mid M B) Q.val (tale (j:=j) G R F₁ F₂ q u T D x y (W y))

def actualMarkedIntegratedJan02 (x : Orbit (mid M B)) (y : Orbit (mid C B)) :
    Phys (mid M B) :=
  (Fintype.card (Forest (ratio G)):ℝ)⁻¹ •
    ∑ D : Forest (ratio G), actualMarkedCarrierJan02 T Q W D x y

def actualMarkedStoveJan02 (x : Orbit (mid M B)) :
    Phys (mid M B) := ∫ y, actualMarkedIntegratedJan02 T Q W x y ∂city (mid C B)

lemma actualMarkedCarrierEnvelopeJan02 (hW : RG.Envelope W)
    (D : Forest (ratio G)) :
    RG.Envelope (uncurry (actualMarkedCarrierJan02 T Q W D)) := by
  let H := fun z : Orbit (mid M B)×Orbit (mid C B) =>
    tale (j:=j) G R F₁ F₂ q u T D z.1 z.2 (W z.2)
  have hh := flex P G R F₁ F₂ q u X T p t D
    (W ∘ Prod.snd) (Env.along hW measurable_snd)
  let K := scaleW (mid M B) Q.val
  exact pole_w H K K.continuous hh

lemma actualMarkedIntegratedEnvelopeJan02 (hW : RG.Envelope W) :
    RG.Envelope (uncurry (actualMarkedIntegratedJan02 T Q W)) := by
  exact Env.scale (RG.Envelope.const _)
    (Env.total _ (fun D=>actualMarkedCarrierEnvelopeJan02 X T p t Q W hW D))

lemma actualMarkedStoveEnvelopeJan02 (hW : RG.Envelope W) :
    RG.Envelope (actualMarkedStoveJan02 T Q W) :=
  Env.marginal (actualMarkedIntegratedEnvelopeJan02 X T p t Q W hW) _

/-- Original relay_F proof with literal arbitrary input vector v.
This is independent of unmarked form or occupied rank. -/
lemma actualMarkedRelayJan02 (x : Orbit (mid M B)) (y : Orbit (mid C B)) :
    beamL (mid M B) (actualMarkedIntegratedJan02 T Q W x y) =
      T.density R.beta y.1 x.1 • beamL (mid C B) (W y) := by
  let L' := ratio G
  letI : Nonempty (Forest L') := Tree.select L' (show Odd G.count.val from X.power.symm ▸ ho)
  let v := W y
  have hp : Fintype.card (Forest L')≠0 := Fintype.card_ne_zero
  have ht (D : Forest L') :
      beamL (mid M B) (actualMarkedCarrierJan02 T Q W D x y)=
       T.density R.beta y.1 x.1 • beamL (mid C B) v := by
    unfold actualMarkedCarrierJan02 tale
    rw [map_smul,map_smul,ans,shoulderL]
    apply congrArg (fun z:ℂ=>T.density R.beta y.1 x.1 • z)
    change inner ℂ (mateK _) _=beamZ _ v
    have hQ := Spire.shuttle G X.power X.size _ (X.trial D (F₂ y) x) X.pe R.J.M
    rw [show inner ℂ _ _=_ from hQ.2 (cartsL (switchG G).symm v)]
    exact Fock.sigh (switchG G).symm.toEmbedding _ (shelfG ..) _ _
  unfold actualMarkedIntegratedJan02
  rw [map_smul,map_sum,sum_congr rfl (fun i _=>ht i),sum_const,card_univ]
  simp only [nsmul_eq_mul,Complex.real_smul,Complex.ofReal_natCast,Complex.ofReal_inv]
  rw [←mul_assoc,inv_mul_cancel₀,one_mul]
  exact_mod_cast hp

/-- Exact marked numerator conservation on the same actual fitted
microscopic field. The envelope justifies both Fubini exchanges. -/
theorem actualMarkedBeamBalanceJan02 (hW : RG.Envelope W) :
    (∫ x, beamZ (mid M B) (actualMarkedStoveJan02 T Q W x) ∂city (mid M B)) =
      ∫ y,beamZ (mid C B) (W y) ∂city (mid C B) := by
  let K := beamL (mid M B)
  let H := fun z : Orbit (mid M B)× Orbit (mid C B) =>
    actualMarkedIntegratedJan02 T Q W z.1 z.2
  have ht : Integrable H ((city _).prod (city _)) :=
    Env.integrableX (actualMarkedIntegratedEnvelopeJan02 X T p t Q W hW) _
  have hp : Integrable (fun z=>K (H z)) _ := K.integrable_comp ht
  calc
    _= K (∫ x,∫ y, H (x,y) ∂city _ ∂city _) :=
      K.integral_comp_comm ht.integral_prod_left
    _=∫ z,K (H z) ∂(city _).prod (city _) := by rw [K.integral_comp_comm ht,integral_prod H ht]
    _=∫ y,∫ x,K (H (x,y)) ∂city _ ∂city _:=integral_prod_symm _ hp
    _= _ := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro y
      simp_rw [H,K,actualMarkedRelayJan02 X T Q W]
      rw [integral_smul_const]
      have hk := (T.isKernel t R.beta).integrable y.1
      rw [city,integral_prod]
      simp only [integral_const,probReal_univ,one_smul,(T.isKernel t R.beta).total,one_smul]
      rfl
      exact hk.comp_fst _

end YM.CF.Pyx

namespace YM.CF.Py.Rate
open Function Filter MeasureTheory Lattice Wilson RG Skye Scree
open Girt Haro
open Vale Vale.Grace
open scoped Mew Classical
variable {K : Teller SU.group} {R : Patch} {L : ChartRatio SU.group}
  {V : Grace K R L} {d : ℝ} {m N B : Side}
  {U : Grasp V.U B d} {W : GivenX V U}
  {J : Robes N V W} {q : Chi} {h x delay : ℝ} {D C R0 : ℝ→ℝ}
  {N0 k : ℕ} {P : Prescription R B}
  {A : Branch W m k x N0} {b : Bet k}

/-- Actual BaseL from the very proof used by original Request.balance.
No physical marked source is inspected, and no replacement geometry. -/
lemma actualMarkedBaseFromSolvedJan02
    (a : A.Bon J q h D delay) (H : Service V U W J q h D C R0 P N0 delay)
    (s : Solved P A 0 b) (i : ℕ) (hi : i<k) :
    Nonempty (BaseL U (A.address i).G (A.gram P b (i+1))
      (A.loom i) (A.loom (i+1)) q J.d) ∧
      ((A.address i).step V).ratio=ratio (A.address i).G ∧
      ((A.address i).step V).patch.Branches ((A.address i).step V).kernel SU.group := by
  let u := A.address i
  let t := a.request i hi
  let F' := A.chargeLevel P b (i+1)
  let β := (b.read (i+1)).re
  let v := A.offset P b (i+1)
  have hb := hat_step i ▸ matched_of_enters (a.clocks (i+1))
    (a.beta_ok H s.toRealQ (i+1) hi).2
  have hF := a.flow (a.charged H s.toRealQ (i+1) hi)
  let F := u.buildIn V (A.T.a (i+1)) β F' v
  have he := t.statv β F' 0 v hb
  have hBase := rig V U W J q t.rocket u.fine t.roof F he.sound u.count
    (ward_m (V.L.mood u.lag) ((show Laurel F K.j h
      (3*dleaf R.L (hat R.L x i)) (3*dleaf R.L (hat R.L x i)) R.L.val from
      hF.laurel ..).lot_p le_rfl le_rfl))
  refine ⟨?_,he.hunt.scaleP,?_⟩
  · rw [A.gram_fine P b i hi]
    exact hBase
  unfold Location.step
  rw [V.L.patch_x]
  exact V.L.cloth
end YM.CF.Py.Rate
end
