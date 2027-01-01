import ActualGroupedSlack

/-! Actual globally smooth ambient extension in real fundamental-link
matrix coordinates. Its restriction to SU2 arrays is exactly the
physical grouped radial block, so smoothness is not a hypothesis on
an abstract kernel. Polynomial link entries and real conjugation
suffice; no gap outside the physical support. The theorem is C∞
existence, NOT a uniform bound on six derivatives or direction moments. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Step18Aux.LocalHeat.Radial
open Paper Matrix Complex YM.CF
open scoped BigOperators Matrix.Norms.L2Operator ContDiff
attribute [local instance] YM.CF.opCStarAlgebra
variable {N:ℕ+}

abbrev RawGauge (N:ℕ+) := Paper.Lattice N×Fin 4 → Matrix (Fin 2) (Fin 2) ℂ

def embedRaw (U:GaugeField N) : RawGauge N := fun e=>(U e).val

section MatrixCoordinates
variable {m:Type*} [Fintype m] [DecidableEq m]

def matrixEntry (p q:m) : Matrix m m ℂ→L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun:=fun A=>A p q
    map_add':=fun _ _=>rfl
    map_smul':=fun _ _=>rfl }

def matrixStar : Matrix m m ℂ→L[ℝ] Matrix m m ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun:=star
    map_add':=star_add
    map_smul':=fun r A=>by rw [StarModule.star_smul]; rfl }


/-- Finite matrix entries give real C∞ smoothness in the exact
operator norm. No entrywise analyticity of a radial bump is asserted. -/
theorem matrix_contDiff_of_entries {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F:E→Matrix m m ℂ} (h:∀ p q,ContDiff ℝ ∞ (fun t=>F t p q)) :
    ContDiff ℝ ∞ F := by
  have he : F=(fun t=>∑ p,∑ q,F t p q • Matrix.single p q (1:ℂ)) := by
    funext t
    conv_lhs => rw [matrix_eq_sum_single (F t)]
    simp
  rw [he]
  exact ContDiff.sum fun p _=>ContDiff.sum fun q _=>(h p q).smul contDiff_const

theorem matrix_trace_contDiff : ContDiff ℝ ∞ (Matrix.trace (n:=m) (R:=ℂ)) := by
  unfold Matrix.trace
  exact ContDiff.sum fun p _=>(matrixEntry p p).contDiff

end MatrixCoordinates

def rawGaugeEval (e:Paper.Lattice N×Fin 4) : RawGauge N→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun:=fun U=>U e
    map_add':=fun _ _=>rfl
    map_smul':=fun _ _=>rfl }

def rawAdjoint (g:Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  of fun a b=>(1/2)*trace (pauli a*(g*pauli b*star g))

theorem rawAdjoint_eq (g:SU2) : rawAdjoint g.val=Paper.adjoint g := rfl

theorem rawAdjoint_contDiff : ContDiff ℝ ∞ rawAdjoint := by
  apply matrix_contDiff_of_entries
  intro a b
  simp only [rawAdjoint,Matrix.of_apply]
  have hg : ContDiff ℝ ∞ (fun g:Matrix (Fin 2) (Fin 2) ℂ=>g*pauli b*star g) :=
    (contDiff_id.mul contDiff_const).mul (matrixStar (m:=Fin 2)).contDiff
  exact contDiff_const.mul (matrix_trace_contDiff.comp (contDiff_const.mul hg))

def rawHopping (cut:Paper.Lattice N) (U:RawGauge N) (i:Fin 4) : FieldOp N :=
  of fun p q=>if p.1+unitStep i=q.1 then
    (if p.1 i=cut i then -1 else 1)*
      ((1:Matrix (Fin 4) (Fin 4) ℂ) p.2.1 q.2.1*rawAdjoint (U (p.1,i)) p.2.2 q.2.2)
    else 0

theorem rawHopping_eq (cut:Paper.Lattice N) (U:GaugeField N) (i:Fin 4) :
    rawHopping cut (embedRaw U) i=hopping cut U i := rfl

theorem rawHopping_contDiff (cut:Paper.Lattice N) (i:Fin 4) :
    ContDiff ℝ ∞ (fun U:RawGauge N=>rawHopping cut U i) := by
  apply matrix_contDiff_of_entries
  intro p q
  simp only [rawHopping,Matrix.of_apply]
  by_cases hp:p.1+unitStep i=q.1
  · simp only [if_pos hp]
    have h := (matrixEntry p.2.2 q.2.2).contDiff.comp
      (rawAdjoint_contDiff.comp (rawGaugeEval (p.1,i)).contDiff)
    exact contDiff_const.mul (contDiff_const.mul h)
  · simp only [if_neg hp]
    exact contDiff_const

def rawH (cut:Paper.Lattice N) (U:RawGauge N) : FieldOp N :=
  onSpin gammaFive * (-1 + ∑ i:Fin 4,
    ((1-(1/2:ℝ)•(rawHopping cut U i+star (rawHopping cut U i)))+
      onSpin (gamma i)*((1/2:ℝ)•(rawHopping cut U i-star (rawHopping cut U i)))))

theorem rawH_eq (cut:Paper.Lattice N) (U:GaugeField N) :
    rawH cut (embedRaw U)=actualH cut U := rfl

theorem rawH_contDiff (cut:Paper.Lattice N) :
    ContDiff ℝ ∞ (rawH cut) := by
  unfold rawH
  refine contDiff_const.mul (contDiff_const.add (ContDiff.sum fun i _=>?_))
  have h:=rawHopping_contDiff cut i
  have hs:=matrixStar.contDiff.comp h
  exact (contDiff_const.sub ((h.add hs).const_smul (1/2:ℝ))).add
    (contDiff_const.mul ((h.sub hs).const_smul (1/2:ℝ)))

def extractSiteBlock (x y:Paper.Lattice N) : FieldOp N→L[ℝ] SiteBlock :=
  LinearMap.toContinuousLinearMap {
    toFun:=fun A=>siteBlock A x y
    map_add':=fun _ _=>rfl
    map_smul':=fun _ _=>rfl }

def rawClippedBlock (cut:Paper.Lattice N) (k:ℕ) (x y:Paper.Lattice N) (U:RawGauge N) : SiteBlock :=
  radialTrunc (innerRadiusSq k) (siteBlock (slack (rawH cut U)^k) x y)

def rawClippedPower (cut:Paper.Lattice N) (k:ℕ) (U:RawGauge N) : FieldOp N :=
  assemble (fun x y=>rawClippedBlock cut k x y U)

theorem rawClippedBlock_eq (cut:Paper.Lattice N) (U:GaugeField N) (k:ℕ) (x y:Paper.Lattice N) :
    rawClippedBlock cut k x y (embedRaw U)=clippedSlackBlock cut U k x y := rfl

theorem rawClippedPower_eq (cut:Paper.Lattice N) (U:GaugeField N) (k:ℕ) :
    rawClippedPower cut k (embedRaw U)=clippedSlackPower cut U k := rfl

theorem rawClippedBlock_contDiff (cut:Paper.Lattice N) (k:ℕ) (x y:Paper.Lattice N) :
    ContDiff ℝ ∞ (rawClippedBlock cut k x y) := by
  unfold rawClippedBlock
  have hH:=rawH_contDiff cut
  have hs : ContDiff ℝ ∞ (fun U:RawGauge N=>slack (rawH cut U)^k) := by
    unfold slack
    exact (contDiff_const.sub ((hH.pow 2).const_smul (1/256:ℝ))).pow k
  exact (radialTrunc_contDiff _).comp ((extractSiteBlock x y).contDiff.comp hs)

theorem rawClippedPower_contDiff (cut:Paper.Lattice N) (k:ℕ) :
    ContDiff ℝ ∞ (rawClippedPower cut k) := by
  apply matrix_contDiff_of_entries
  intro p q
  exact (matrixEntry p.2 q.2).contDiff.comp (rawClippedBlock_contDiff cut k p.1 q.1)

theorem rawClippedBlock_global_bound (cut:Paper.Lattice N) (k:ℕ) (x y:Paper.Lattice N) (U:RawGauge N) :
    hsNorm (rawClippedBlock cut k x y U)≤2*Real.sqrt 12*rho^k := by
  unfold rawClippedBlock
  apply (radialTrunc_hsNorm_le (innerRadiusSq_pos k) _).trans
  unfold innerRadiusSq
  rw [show 2*k=k*2 by omega,pow_mul,Real.sqrt_mul (by norm_num : (0:ℝ)≤12),Real.sqrt_sq (pow_nonneg rho_pos.le _)]
  ring_nf
  exact le_rfl

#print axioms matrix_contDiff_of_entries
#print axioms rawAdjoint_eq
#print axioms rawAdjoint_contDiff
#print axioms rawH_eq
#print axioms rawH_contDiff
#print axioms rawClippedPower_eq
#print axioms rawClippedBlock_contDiff
#print axioms rawClippedPower_contDiff
#print axioms rawClippedBlock_global_bound
end Step18Aux.LocalHeat.Radial
