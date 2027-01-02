import CrossPhysical
import BoundarySeam
import Paper.Wilson

/-! # Time reflection on the target lattice fields

The target cut starts the antiperiodic hop at N/2. The spin reflection
therefore has an extra sign on the final slice of the positive half.
The two seam factors cancel inside each chiral bilinear.
-/
namespace Paper.Reflection
open Matrix Occupied YM.CF YM.CF.Fock YM.CF.Mir
open scoped Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra componentOrder
noncomputable section
variable {N : ℕ+}

theorem opposite_seam (hN : Even N.val) (x : Lattice N) (hx : (x 3).val < N.val/2) :
    edging (opposite N) (mirrorCut (opposite N)) x * seamOrientation (opposite N) =
      (if (x 3).val+1 = N.val/2 then (-1 : ℂ) else 1) := by
  obtain ⟨k,hk⟩ := hN
  change N.val = k + k at hk
  have hn : 2 ≤ N.val := by omega
  have hm : (opposite N 3).val = N.val/2 := ZMod.val_natCast_of_lt (by omega)
  have h2 : opposite N 3 + opposite N 3 = 0 := by
    unfold opposite
    rw [← Nat.cast_add,show N.val/2 + N.val/2 = N.val by omega,ZMod.natCast_self]
  have hd : (-2 - opposite N 3 - opposite N 3).val = N.val-2 := by
    have e : -2 - opposite N 3 - opposite N 3 = ((N.val-2 : ℕ) : ZMod N.val) := by
      rw [Nat.cast_sub hn,ZMod.natCast_self,Nat.cast_ofNat,← sub_add_eq_sub_sub,h2]
      ring
    rw [e,ZMod.val_natCast_of_lt (by omega)]
  have ha : (x 3 - opposite N 3).val + (opposite N 3).val = (x 3).val ∨
      (x 3 - opposite N 3).val + (opposite N 3).val = (x 3).val + N.val := by
    rcases lt_or_ge ((x 3 - opposite N 3).val + (opposite N 3).val) N.val with h|h
    · left
      simpa only [sub_add_cancel] using (ZMod.val_add_of_lt h).symm
    · right
      simpa only [sub_add_cancel] using ZMod.val_add_val_of_le h
  rw [edging_mirror_time,edgeF,hd,seamOrientation,hm,if_neg (lt_irrefl _)]
  split_ifs <;> norm_num <;> omega

theorem opposite_gluino (hN : Even N.val) (x : Lattice N) (hx : (x 3).val < N.val/2)
    (s : Fin 4) (a : Fin 3) :
    reflectedGluino (opposite N) (x,s,a) =
      (-Complex.I * (chargeConj * gamma 3) (Fin.rev s) s *
        (if (x 3).val+1 = N.val/2 then (-1 : ℂ) else 1)) •
          gluino (coarseMirror x,Fin.rev s,a) := by
  rw [reflectedGluino_apply,mul_assoc _ (edging _ _ _),opposite_seam hN x hx]

private def chiral (u : Bool) : Matrix (Fin 4) (Fin 4) ℂ :=
  chargeConj * ((1/2:ℂ) • (1 + (if u then 1 else -1 : ℂ) • gammaFive))

set_option maxHeartbeats 1600000 in
private theorem chiral_flip (u : Bool) (s t : Fin 4) :
    star (chiral u s t) * ((-Complex.I * (chargeConj * gamma 3) (Fin.rev s) s) *
      (-Complex.I * (chargeConj * gamma 3) (Fin.rev t) t)) =
        chiral (!u) (Fin.rev s) (Fin.rev t) := by
  cases u <;> fin_cases s <;> fin_cases t <;>
    simp [chiral,chargeConj,gamma,gammaFive,Fin.rev,Matrix.mul_apply,Fin.sum_univ_four,
      Matrix.one_apply]

private theorem chiral_phase (cut x : Lattice N) (u : Bool) (s t : Fin 4) :
    star (chiral u s t) *
      ((-Complex.I * (chargeConj * gamma 3) (Fin.rev s) s *
        edging cut (mirrorCut cut) x * seamOrientation cut) *
       (-Complex.I * (chargeConj * gamma 3) (Fin.rev t) t *
        edging cut (mirrorCut cut) x * seamOrientation cut)) =
    chiral (!u) (Fin.rev s) (Fin.rev t) := by
  rw [mul_mul_mul_comm (_ * _) (seamOrientation cut) (_ * _) (seamOrientation cut),
    seamOrientation_sq,mul_one,mul_mul_mul_comm _ (edging _ _ _) _ (edging _ _ _),
    edging_n,mul_one,chiral_flip]

theorem physical_theta_bilinear (cut x : Lattice N) (U V : GaugeField (N*2)) (u : Bool) :
    theta (reflectionUnit cut) (rawSource (physicalJ N) (physicalJ_skew N)
      (latticeField x U (.bilinear u))) =
        rawSource (physicalJ N) (physicalJ_skew N)
          (latticeField (coarseMirror x) V (.bilinear (!u))) := by
  have h6 : theta (reflectionUnit cut) ((6:ℕ) • (1 : FC (Component N))) =
      (6:ℕ) • (1 : FC (Component N)) := by
    rw [← Nat.cast_smul_eq_nsmul ℂ,theta_smul,theta_one]
    simp
  simp only [latticeField,map_sub,map_nsmul,map_one,map_sum,map_smul,map_mul,
    theta_sub,theta_sum,theta_smul,theta_mul,physical_theta_gluino,h6]
  apply congrArg (fun A : FC (Component N) => A - (6:ℕ) • 1)
  let e : Fin 4 ≃ Fin 4 := ⟨Fin.rev,Fin.rev,Fin.rev_rev,Fin.rev_rev⟩
  refine Fintype.sum_equiv e _ _ fun s => ?_
  refine Fintype.sum_equiv e _ _ fun t => ?_
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [reflectedGluino_apply,reflectedGluino_apply,map_smul,map_smul,
    smul_mul_assoc,mul_smul_comm _ (rawSource _ _ _),smul_smul,smul_smul,mul_assoc]
  exact congrArg (fun z : ℂ => z • _) (chiral_phase cut x u s t)

theorem physical_theta_gluino_opposite (hN : Even N.val) (x : Lattice N)
    (hx : (x 3).val + 1 < N.val/2) (s : Fin 4) (a : Fin 3) :
    theta (reflectionUnit (opposite N)) (rawSource (physicalJ N) (physicalJ_skew N)
      (gluino (x,s,a))) =
      (-Complex.I * (chargeConj * gamma 3) (Fin.rev s) s) •
        rawSource (physicalJ N) (physicalJ_skew N) (gluino (coarseMirror x,Fin.rev s,a)) := by
  rw [physical_theta_gluino,opposite_gluino hN x (by omega),if_neg hx.ne,mul_one,map_smul]

private theorem trace_pauli_inv (g : SU2) (a : Fin 3) :
    trace (pauli a * (g⁻¹).val) = -trace (pauli a * g.val) := by
  have hg := mem_specialUnitaryGroup_iff.mp g.property
  have he : (g⁻¹).val = g.val.adjugate := by
    have ht : (g⁻¹).val * g.val = 1 := congrArg Subtype.val (inv_mul_cancel g)
    rw [← one_mul g.val.adjugate,← ht,mul_assoc,mul_adjugate,hg.2,one_smul,mul_one]
  rw [he,adjugate_fin_two]
  fin_cases a <;> simp [pauli,trace_fin_two,Matrix.vecMul,dotProduct,Fin.sum_univ_two] <;> ring

theorem fieldStrength_star (U : GaugeField (N*2)) (x : Lattice N) (i j : Fin 4) (a : Fin 3) :
    star (fieldStrength U x i j a) = fieldStrength U x i j a := by
  let g := plaquette U (fineSite x) i j
  have hp : star (pauli a) = pauli a := by
    ext s t
    fin_cases a <;> fin_cases s <;> fin_cases t <;> simp [pauli]
  have he : star (trace (pauli a * g.val)) = -trace (pauli a * g.val) := by
    rw [← trace_conjTranspose,← Matrix.star_eq_conjTranspose,star_mul,hp,trace_mul_comm]
    exact trace_pauli_inv g a
  change star (trace (pauli a * g.val) / (2*Complex.I)) = _
  rw [star_div₀,he,star_mul',show star (2:ℂ) = 2 by norm_num,show star Complex.I = -Complex.I from Complex.conj_I]
  simp [fieldStrength,g]

theorem fieldStrength_mirror_space (U : GaugeField (N*2)) (x : Lattice N)
    {i j : Fin 4} (hi : i ≠ 3) (hj : j ≠ 3) (a : Fin 3) :
    fieldStrength (mirrorFineLinks U) x i j a =
      fieldStrength U (coarseMirror x) i j a := by
  rw [fieldStrength,fieldStrength,plaquette_mirror_space U _ hi hj,fineSite_coarseMirror]

theorem fieldStrength_mirror_time (U : GaugeField (N*2)) (x : Lattice N)
    {i : Fin 4} (hi : i ≠ 3) (a : Fin 3) :
    let y := fineMirror (fineSite x + unitStep 3)
    fieldStrength (mirrorFineLinks U) x i 3 a =
      -(trace (pauli a * ((U (y,3))⁻¹ * plaquette U y i 3 * U (y,3)).val) / (2*Complex.I)) := by
  intro y
  rw [fieldStrength,plaquette_mirror_time U _ hi]
  have he : (U (y,3))⁻¹ * (plaquette U y i 3)⁻¹ * U (y,3) =
      ((U (y,3))⁻¹ * plaquette U y i 3 * U (y,3))⁻¹ := by group
  rw [he,trace_pauli_inv,neg_div]

/-- The time plaquette is the reflected oriented plaquette, including
its change of base point. The star on the coefficient drops by reality. -/
def reflectedField (cut x : Lattice N) (U : GaugeField (N*2)) : Field → Grassmann N
  | .bilinear u => latticeField (coarseMirror x) U (.bilinear (!u))
  | .strength i j s => ∑ a, fieldStrength (mirrorFineLinks U) x i j a •
      reflectedGluino cut (x,s,a)

theorem physical_theta_field (cut x : Lattice N) (U : GaugeField (N*2)) (m : Field) :
    theta (reflectionUnit cut) (rawSource (physicalJ N) (physicalJ_skew N)
      (latticeField x (mirrorFineLinks U) m)) =
        rawSource (physicalJ N) (physicalJ_skew N) (reflectedField cut x U m) := by
  cases m with
  | bilinear u => exact physical_theta_bilinear cut x (mirrorFineLinks U) U u
  | strength i j s =>
    simp only [latticeField,reflectedField,map_sum,map_smul,theta_sum,theta_smul,
      fieldStrength_star,physical_theta_gluino]

theorem reflectedField_strength_space (hN : Even N.val) (x : Lattice N)
    (hx : (x 3).val + 1 < N.val/2) (U : GaugeField (N*2))
    {i j : Fin 4} (hi : i ≠ 3) (hj : j ≠ 3) (s : Fin 4) :
    reflectedField (opposite N) x U (.strength i j s) =
      (Complex.I * conjugation (.strength i j s) (.strength i j (Fin.rev s))) •
        latticeField (coarseMirror x) U (.strength i j (Fin.rev s)) := by
  simp only [reflectedField,latticeField,fieldStrength_mirror_space U x hi hj,
    opposite_gluino hN x (by omega),if_neg hx.ne,mul_one,conjugation,if_true,
    and_self,Finset.smul_sum,smul_smul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [neg_mul,mul_neg Complex.I,mul_comm (fieldStrength U _ _ _ _)]

set_option maxHeartbeats 800000 in
theorem fieldStrength_positive (x : Lattice N) (hx : (x 3).val < N.val/2)
    {U V : GaugeField (N*2)} (h : ∀ e ∈ boundaryEdges N ∪ positiveEdges N, U e = V e)
    (i j : Fin 4) (a : Fin 3) :
    fieldStrength U x i j a = fieldStrength V x i j a := by
  have ht : (fineSite x 3).val = 2*(x 3).val+1 := by
    apply ZMod.val_natCast_of_lt
    change 2*(x 3).val+1 < N.val * 2
    omega
  have he (r t : Fin 4) (hrt : r < t) :
      plaquette U (fineSite x) r t = plaquette V (fineSite x) r t := by
    have hp : (fineSite x,r,t) ∈ positiveFaces N := by
      simp only [mem_positiveFaces,mem_positiveEdges,faceEdge,ht]
      split <;> omega
    exact positive_plaquette_congr (U:=U) (V:=V) (fineSite x,r,t) hp hrt h
  have hp : plaquette U (fineSite x) i j = plaquette V (fineSite x) i j := by
    rcases lt_trichotomy i j with hij|hij|hij
    · exact he i j hij
    · subst j
      simp [plaquette]
    · rw [plaquette_flip U,plaquette_flip V,he j i hij]
  rw [fieldStrength,fieldStrength,hp]

theorem latticeField_splice (x : Lattice N) (hx : (x 3).val < N.val/2)
    (m : Field) (G X Y : GaugeField (N*2)) :
    latticeField x (splice G X Y) m = latticeField x (splice G X X) m := by
  cases m with
  | bilinear u => rfl
  | strength i j s =>
    simp only [latticeField]
    refine Finset.sum_congr rfl fun a _ => ?_
    have he : ∀ e ∈ boundaryEdges N ∪ positiveEdges N, splice G X Y e = splice G X X e := by
      intro e h
      rcases Finset.mem_union.mp h with hb|hp
      · rw [splice_boundary _ _ _ hb,splice_boundary _ _ _ hb]
      · rw [splice_positive _ _ _ hp,splice_positive _ _ _ hp]
    rw [fieldStrength_positive x hx he]

def fieldParity : Field → Bool
  | .bilinear _ => false
  | .strength _ _ _ => true

theorem fieldParity_iff (m : Field) : fieldParity m = true ↔ m.fermionic := by
  cases m <;> simp [fieldParity,Field.fermionic]

theorem raw_latticeField_sector (x : Lattice N) (hx : (x 3).val < N.val/2)
    (U : GaugeField (N*2)) (m : Field) :
    Sector (timeSide N) (fieldParity m)
      (rawSource (physicalJ N) (physicalJ_skew N) (latticeField x U m)) := by
  have hg (s : Fin 4) (a : Fin 3) : (x,s,a) ∈ timeSide N := (mem_timeSide _).mpr hx
  cases m with
  | bilinear u =>
    simp only [latticeField,map_sub,map_sum,map_smul,map_mul,map_nsmul,map_one]
    rw [sub_eq_add_neg]
    apply Sector.add
    · refine Sector.sumS _ _ fun s _ => Sector.sumS _ _ fun t _ => Sector.sumS _ _ fun a _ => ?_
      exact ((raw_gluino_sector (hg s a)).mul (raw_gluino_sector (hg t a))).scale _
    · rw [← Nat.cast_smul_eq_nsmul ℂ,← neg_smul]
      exact Sector.one.scale _
  | strength i j s =>
    simp only [latticeField,map_sum,map_smul]
    exact Sector.sumS _ _ fun a _ => (raw_gluino_sector (hg s a)).scale _

open YM.CF.Reflect MeasureTheory
open scoped ComplexOrder

theorem raw_latticeField_continuous (x : Lattice N) (m : Field) :
    Continuous fun U => rawSource (physicalJ N) (physicalJ_skew N) (latticeField x U m) := by
  cases m with
  | bilinear u =>
    simp only [latticeField]
    exact continuous_const
  | strength i j s =>
    simp only [latticeField,map_sum,map_smul]
    refine continuous_finsetSum _ fun a _ => ?_
    have he : Continuous fun U : GaugeField (N*2) => fieldStrength U x i j a :=
      (Continuous.matrix_trace (continuous_const.mul
        (continuous_subtype_val.comp (plaquette_continuous (M:=N*2) (fineSite x) i j)))).div_const _
    exact he.smul continuous_const

def fieldPair (cut x : Lattice N) (m : Field) (U : GaugeField (N*2)) : Grassmann N :=
  chord (fieldParity m) • (reflectedField cut x U m * latticeField x U m)

theorem fieldPair_raw (cut x : Lattice N) (m : Field) (U : GaugeField (N*2)) :
    rawSource (physicalJ N) (physicalJ_skew N) (fieldPair cut x m U) =
      chord (fieldParity m) • (theta (reflectionUnit cut)
        (rawSource (physicalJ N) (physicalJ_skew N) (latticeField x (mirrorFineLinks U) m)) *
        rawSource (physicalJ N) (physicalJ_skew N) (latticeField x U m)) := by
  rw [fieldPair,map_smul,map_mul,physical_theta_field]

theorem fieldPair_continuous (cut x : Lattice N) (m : Field) :
    Continuous fun U => rawSource (physicalJ N) (physicalJ_skew N) (fieldPair cut x m U) := by
  simp only [fieldPair_raw]
  have hp := raw_latticeField_continuous x m
  have hn := (theta_cont (reflectionUnit cut)).comp (hp.comp (mirrorFineLinks_continuous N))
  exact (continuous_const (y:=chord (fieldParity m))).smul (hn.mul hp)

def fieldBox (x : Lattice N) (m : Field) (G : GaugeField (N*2)) :
    CBox (GaugeField (N*2)) (Component N) :=
  BoundedContinuousFunction.mkOfCompact ⟨fun X =>
    rawSource (physicalJ N) (physicalJ_skew N) (latticeField x (splice G X X) m),
      (raw_latticeField_continuous x m).comp
        ((splice_continuous G).comp (continuous_id.prodMk continuous_id))⟩

theorem fieldBox_hut (x : Lattice N) (hx : (x 3).val < N.val/2)
    (m : Field) (G : GaugeField (N*2)) :
    Hut (timeSide N) (fieldParity m) (fieldBox x m G) :=
  fun X => raw_latticeField_sector x hx (splice G X X) m

theorem fieldPair_splice (cut x : Lattice N) (hx : (x 3).val < N.val/2)
    (m : Field) (G X Y : GaugeField (N*2)) :
    rawSource (physicalJ N) (physicalJ_skew N) (fieldPair cut x m (splice G X Y)) =
      chord (fieldParity m) •
        (theta (reflectionUnit cut) (fieldBox x m G Y) * fieldBox x m G X) := by
  rw [fieldPair_raw,splice_mirror,latticeField_splice x hx m G Y X,
    latticeField_splice x hx m G X Y]
  rfl

theorem thermal_field_pair_nonneg (cut : Lattice N) (hN : Even N.val)
    (x : Lattice N) (hx : (x 3).val < N.val/2) (m : Field)
    (β : ℝ) {w : SU2 → ℝ} (hw : IsCutoff w) (u : ℝ) (hu : 0 ≤ u) (k : ℕ) :
    0 ≤ ∫ U, (reflectedWeight β w cut u k U : ℂ) *
      thermalReading cut U u (fieldPair cut x m U) ∂gaugeMeasure (N*2) :=
  thermal_paired_nonneg cut β hw hN (fieldPair cut x m) (fieldPair_continuous cut x m)
    (fieldBox x m) (fieldBox_hut x hx m) (fieldPair_splice cut x hx m)
    u hu k (physical_crossing_faced cut hN)

theorem heat_field_pair_nonneg (cut : Lattice N) (hN : Even N.val)
    (x : Lattice N) (hx : (x 3).val < N.val/2) (m : Field)
    (β : ℝ) {w : SU2 → ℝ} (hw : IsCutoff w) :
    let u := 8 * Real.log (N.val:ℝ)^2
    let k := ⌈3072 * Real.log (N.val:ℝ)^2⌉₊
    let μ := stripLaw cut u k (weightLaw (wilsonFamily N β hw))
    0 ≤ heatMoment cut μ (fieldPair cut x m) / heatMoment cut μ (fun _ => 1) := by
  dsimp only
  rw [← transferMoment_quotient cut β hw hN]
  have hp : 0 ≤ transferMoment cut β w (fieldPair cut x m) :=
    thermal_field_pair_nonneg cut hN x hx m β hw
      (8 * Real.log (N.val:ℝ)^2) (by positivity) _
  exact div_nonneg hp (transferMoment_vacuum cut β hw hN).le

theorem fieldStrength_flip (U : GaugeField (N*2)) (x : Lattice N)
    (i j : Fin 4) (a : Fin 3) :
    fieldStrength U x j i a = -fieldStrength U x i j a := by
  rw [fieldStrength,fieldStrength,plaquette_flip,trace_pauli_inv,neg_div]

theorem fieldPair_bilinear (cut x : Lattice N) (u : Bool) (U : GaugeField (N*2)) :
    fieldPair cut x (.bilinear u) U =
      latticeField (coarseMirror x) U (.bilinear (!u)) * latticeField x U (.bilinear u) := by
  simp only [fieldPair,fieldParity,chord,reflectedField,if_false,Bool.false_eq_true,one_smul]

theorem fieldPair_strength_space (hN : Even N.val) (x : Lattice N)
    (hx : (x 3).val + 1 < N.val/2) (U : GaugeField (N*2))
    {i j : Fin 4} (hi : i ≠ 3) (hj : j ≠ 3) (s : Fin 4) :
    fieldPair (Paper.opposite N) x (.strength i j s) U =
      (-conjugation (.strength i j s) (.strength i j (Fin.rev s))) •
        (latticeField (coarseMirror x) U (.strength i j (Fin.rev s)) *
          latticeField x U (.strength i j s)) := by
  rw [fieldPair,reflectedField_strength_space hN x hx U hi hj,smul_mul_assoc,smul_smul]
  simp only [chord,fieldParity,if_true,← mul_assoc,Complex.I_mul_I,neg_one_mul]

theorem heat_target_bilinear_nonneg (hN : Even N.val)
    (x : Lattice N) (hx : (x 3).val < N.val/2) (v : Bool)
    (β : ℝ) {w : SU2 → ℝ} (hw : IsCutoff w) :
    let u := 8 * Real.log (N.val:ℝ)^2
    let k := ⌈3072 * Real.log (N.val:ℝ)^2⌉₊
    let μ := stripLaw (Paper.opposite N) u k (weightLaw (wilsonFamily N β hw))
    0 ≤ heatMoment (Paper.opposite N) μ (fun U =>
        latticeField (coarseMirror x) U (.bilinear (!v)) * latticeField x U (.bilinear v)) /
      heatMoment (Paper.opposite N) μ (fun _ => 1) := by
  have h := heat_field_pair_nonneg (Paper.opposite N) hN x hx (.bilinear v) β hw
  rwa [funext (fieldPair_bilinear (Paper.opposite N) x v)] at h

end
end Paper.Reflection
