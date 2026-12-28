import XuGap.BandFamily

/-!
# The two physical supercharges on all positive energy intervals
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
  (X : ContinuumSector S L ι)


theorem swap_family {A B a b P : H →L[ℂ] H}
    (hp : OrthogonalBand P) (h : B*P = b)
    (ha : ContinuousLinearMap.adjoint A = B)
    (hb : ContinuousLinearMap.adjoint a = b) : P*A = a := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  rw [ContinuousLinearMap.mul_apply,← hp.hermitian,
    ← ContinuousLinearMap.adjoint_inner_left,ha,← ContinuousLinearMap.mul_apply,h,
    ← hb,ContinuousLinearMap.adjoint_inner_left]

theorem ContinuumSector.charge_family (i : Fin 2) :
    BandFamily S (X.fields.susy.bandQ X.energy i) ∧
      BandFamily S (X.fields.susy.bandBar X.energy i) := by
  have k {b d : ℝ} (hb : 0 < b) (hd : b ≤ d) (x : H) :
      X.energy.core (hb.trans_le hd).le (S.cut b x) = X.energy.core hb.le x :=
    Subtype.ext (DFunLike.congr_fun (S.larger b d hd) x)
  have h {b d : ℝ} (hb : 0 < b) (hd : b ≤ d) :
      X.fields.susy.bandQ X.energy i d * S.cut b = X.fields.susy.bandQ X.energy i b := by
    simp only [Superalgebra.bandQ,dif_pos hb.le,dif_pos (hb.trans_le hd).le]
    apply ContinuousLinearMap.ext
    intro x
    exact congrArg (fun u => (X.fields.susy.Q i u : H)) (k hb hd x)
  have g {b d : ℝ} (hb : 0 < b) (hd : b ≤ d) :
      X.fields.susy.bandBar X.energy i d * S.cut b = X.fields.susy.bandBar X.energy i b := by
    simp only [Superalgebra.bandBar,dif_pos hb.le,dif_pos (hb.trans_le hd).le]
    apply ContinuousLinearMap.ext
    intro x
    exact congrArg (fun u => (X.fields.susy.bar i u : H)) (k hb hd x)
  have t {b : ℝ} (hb : 0 < b) :
      ContinuousLinearMap.adjoint (X.fields.susy.bandQ X.energy i b) =
        X.fields.susy.bandBar X.energy i b := by
    simp only [Superalgebra.bandQ,Superalgebra.bandBar,dif_pos hb.le,
      X.fields.susy.cut_adjoint]
  have t' {b : ℝ} (hb : 0 < b) :
      ContinuousLinearMap.adjoint (X.fields.susy.bandBar X.energy i b) =
        X.fields.susy.bandQ X.energy i b := by rw [← t hb,ContinuousLinearMap.adjoint_adjoint]
  exact ⟨⟨fun hb hd => swap_family (S.cut_band _) (g hb hd) (t (hb.trans_le hd)) (t hb),
    h,fun hb => X.Q_move hb.le i⟩,
    ⟨fun hb hd => swap_family (S.cut_band _) (h hb hd) (t' (hb.trans_le hd)) (t' hb),
    g,fun hb => X.bar_move hb.le i⟩⟩

theorem ContinuumSector.spin_family (u : WeylPair) :
    BandFamily S (fun d => X.spinBandQ d u) ∧
      BandFamily S (fun d => X.spinBandBar d u) :=
  ⟨XuGap.spin_family (fun i => (X.charge_family i).1) u,
    XuGap.spin_family (fun i => (X.charge_family i).2) (conj u)⟩

include X in
theorem ContinuumSector.ray_family (u : WeylPair) :
    BandFamily S (fun d => S.rayMoment d u) := by
  obtain ⟨a,b⟩ := X.spin_family u
  have k := ((a.mul b).add (b.mul a)).scale (2:ℂ)⁻¹
  have h {d : ℝ} (hd : 0 < d) :
      (2:ℂ)⁻¹ • (X.spinBandQ d u * X.spinBandBar d u +
        X.spinBandBar d u * X.spinBandQ d u) = S.rayMoment d u := by
    rw [X.spin_bracket u hd.le,inv_smul_smul₀ (by norm_num)]
  constructor
  · intro b d hb hd
    simpa only [h hb,h (hb.trans_le hd)] using k.left hb hd
  · intro b d hb hd
    simpa only [h hb,h (hb.trans_le hd)] using k.right hb hd
  · exact fun _ => S.ray_move _ u

#print axioms XuGap.swap_family
#print axioms XuGap.ContinuumSector.charge_family
#print axioms XuGap.ContinuumSector.spin_family
#print axioms XuGap.ContinuumSector.ray_family

end XuGap
