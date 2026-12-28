import XuGap.ActualU2AdmittedSkew
import XuGap.ActualU2JDet
import XuGap.ActualU2PfaffianReal
import Mathlib.Tactic.FunProp
set_option linter.unusedSectionVars false
namespace XuGap.ActualU2VacuumSign
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators
open ActualFiniteSU2OverlapU01 ActualU2SpinReality ActualU2GWAlgebra ActualU2AdmittedSkew
open ActualU2JDet ActualU2GaugeMass ActualU2PfaffianCongruence ActualU2PfaffianBinomial ActualU2PfaffianReal
open ActualU1SourceWellDefinedU01 ActualU1MatrixSpectralU01
variable {n:ℕ} [NeZero n]

theorem ordered_mul (A B:Op n) : orderedMatrix (A*B)=orderedMatrix A*orderedMatrix B := by
  change Matrix.reindexAlgEquiv ℂ ℂ (slotOrder n) (A*B)=_
  exact map_mul (Matrix.reindexAlgEquiv ℂ ℂ (slotOrder n)) A B

theorem ordered_transpose (A:Op n) : orderedMatrix Aᵀ=(orderedMatrix A)ᵀ := rfl

theorem ordered_conj (A:Op n) : orderedMatrix (A.map star)=(orderedMatrix A).map star := rfl

theorem slotCount_even (n:ℕ) : Even (slotCount n) := by
  use 6*n^4
  rw [slotCount_eq]
  ring

theorem pf_congr_even {N:ℕ} (h:Even N) (A T:Matrix (Fin N) (Fin N) ℂ) :
    pfaffianOrdered N (Tᵀ*A*T)=T.det*pfaffianOrdered N A := by
  rcases h with ⟨r,hr⟩
  rw [←Nat.mul_two] at hr
  subst N
  exact actual_ordered_pf_congr r A T

theorem pf_real_even {N:ℕ} (h:Even N) (A T:Matrix (Fin N) (Fin N) ℂ)
    (hT:T.det=1) (hA:A.map star=Tᵀ*A*T) : star (pfaffianOrdered N A)=pfaffianOrdered N A := by
  rcases h with ⟨r,hr⟩
  rw [←Nat.mul_two] at hr
  subst N
  exact actual_pf_reality_from_congruence r A T hT hA

theorem massive_star (β:ℝ) (U:Config n) (h:gaugeDensity β U≠0) (m:ℝ) :
    star (massive U m)=chir*massive U m*chir := by
  unfold massive
  rw [star_add,star_smul,star_smul,star_one,actual_overlap_star β U h]
  simp only [starRingEnd_apply,Complex.conj_ofReal, mul_add,add_mul,mul_smul_comm,smul_mul_assoc,one_mul,mul_one,
    mul_assoc,←mul_assoc chir chir,actual_chir_sq,one_mul]
  rw [show star (m:ℂ)=(m:ℂ) from Complex.conj_ofReal _,show star ((1-m:ℝ):ℂ)=((1-m:ℝ):ℂ) from Complex.conj_ofReal _]

theorem map_star_transpose (A:Op n) : A.map star=(star A)ᵀ := rfl

theorem charge_real : (charge (n:=n)).map star=charge := by
  rw [charge_eq]
  change ((-J*chir):Op n).map (starRingEnd ℂ)=_ 
  rw [Matrix.map_mul]
  change ((-J:Op n).map (starRingEnd ℂ))*(chir.map (starRingEnd ℂ)) = -J*chir
  have hn : (-J:Op n).map (starRingEnd ℂ) = -J := by
    ext i j
    change star (-(J (n:=n)) i j)=-(J (n:=n)) i j
    rw [star_neg]
    exact congrFun (congrFun J_real i) j |> congrArg Neg.neg
  rw [hn]
  change -J*(chir.map star) = _
  rw [chir_real]

theorem actual_massive_conj_J (β:ℝ) (U:Config n) (h:gaugeDensity β U≠0) (m:ℝ) :
    ((massive U m).map star)*J=J*massive U m := by
  let D := massive U m
  have hd : Dᵀ*charge=charge*D := actual_massive_charge_bilinear β U h m
  rw [charge_eq] at hd
  simp only [neg_mul,mul_neg,neg_inj] at hd
  change (D.map star)*J=J*D
  rw [map_star_transpose,massive_star β U h,Matrix.transpose_mul,Matrix.transpose_mul,chir_transpose]
  change chir*(Dᵀ*chir)*J=J*D
  calc
    _ = chir*(Dᵀ*(chir*J)) := by simp [mul_assoc]
    _ = chir*(Dᵀ*(J*chir)) := by rw [chir_J_commute]
    _ = chir*((J*chir)*D) := by rw [hd]
    _ = J*D := by rw [←mul_assoc chir (J*chir) D,←mul_assoc chir J chir,chir_J_commute,mul_assoc J chir chir,actual_chir_sq,mul_one]

theorem actual_majorana_conj (β:ℝ) (U:Config n) (h:gaugeDensity β U≠0) (m:ℝ) :
    (majoranaMatrix U m).map star=Jᵀ*(majoranaMatrix U m)*J := by
  let D:=massive U m
  have hD : (D.map star)*J=J*D := actual_massive_conj_J β U h m
  have hbar : D.map star=-(J*D*J) := by
    have hh := congrArg (fun M:Op n=>M*J) hD
    change (D.map star*J)*J=(J*D)*J at hh
    rw [mul_assoc,J_square,mul_neg,mul_one] at hh
    exact neg_eq_iff_eq_neg.mp hh
  unfold majoranaMatrix
  change (charge*D).map (starRingEnd ℂ) = Jᵀ*(charge*D)*J
  rw [Matrix.map_mul]
  change charge.map star * D.map star = Jᵀ*(charge*D)*J
  rw [charge_real,hbar,J_transpose]
  have hc : charge (n:=n)*J=J*charge := by
    rw [charge_eq]
    simp only [neg_mul,mul_neg]
    rw [mul_assoc,chir_J_commute,←mul_assoc]
  simp only [mul_neg,neg_mul,mul_assoc]
  rw [←mul_assoc charge J,hc,mul_assoc]

theorem vacuum_real (β:ℝ) (U:Config n) (h:gaugeDensity β U≠0) (m:ℝ) :
    star (vacuum U m)=vacuum U m := by
  unfold vacuum
  apply pf_real_even (slotCount_even n) _ (orderedMatrix J) ordered_J_det
  rw [←ordered_conj,actual_majorana_conj β U h,ordered_mul,ordered_mul,ordered_transpose]

theorem overlap_complement_norm (β:ℝ) (U:Config n) (h:gaugeDensity β U≠0) :
    ‖1-overlap U‖≤1 := by
  let V:Op n := chir*polarity (wilsonH U)
  have hV:‖V‖=1 := unitary_norm V (overlap_unitary_factor β U h)
  have he:1-overlap U=(1/2:ℂ) • (1-V) := by
    unfold overlap
    change 1-(1/2:ℂ) • (1+V)=(1/2:ℂ) • (1-V)
    module
  rw [he,norm_smul,show ‖(1/2:ℂ)‖=1/2 by norm_num]
  have hh := norm_sub_le (1:Op n) V
  rw [norm_one,hV] at hh
  linarith

theorem vacuum_massive_nonzero (β:ℝ) (U:Config n) (h:gaugeDensity β U≠0)
    (m:ℝ) (hm:0<m) (hm1:m≤1)
    (hc:pfaffianOrdered (slotCount n) (orderedMatrix (charge (n:=n)))≠0) : vacuum U m≠0 := by
  let Z:Op n := ((1-m:ℝ):ℂ) • (1-overlap U)
  have hz : ‖Z‖<1 := by
    dsimp [Z]
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
    have hh := overlap_complement_norm β U h
    calc
      _ ≤ (1-m)*1 := mul_le_mul_of_nonneg_left hh (by linarith)
      _ < _ := by linarith
  have he : massive U m=1-Z := by
    dsimp [massive,Z]
    module
  have hzb : Zᵀ*charge=charge*Z := by
    have hh := actual_massive_charge_bilinear β U h m
    rw [he,Matrix.transpose_sub,Matrix.transpose_one,sub_mul,mul_sub,one_mul,mul_one] at hh
    exact sub_right_inj.mp hh
  have hcong := binMatrix_congr_to_C charge Z hz hzb
  have H := pf_congr_even (slotCount_even n) (orderedMatrix (majoranaMatrix U m)) (orderedMatrix (binMatrix Z))
  rw [←ordered_transpose,←ordered_mul,←ordered_mul,majoranaMatrix,he,hcong] at H
  intro hp
  unfold vacuum majoranaMatrix at hp
  rw [he] at hp
  rw [hp,mul_zero] at H
  exact hc H

theorem vacuum_mass_continuous (U:Config n) : Continuous (fun m:ℝ=>vacuum U m) := by
  unfold vacuum pfaffianOrdered
  apply orderedWord_continuous
  · unfold orderedMatrix majoranaMatrix massive
    fun_prop
  · exact continuous_const

theorem vacuum_im_zero (β:ℝ) (U:Config n) (h:gaugeDensity β U≠0) (m:ℝ) : (vacuum U m).im=0 := by
  have hh := congrArg Complex.im (vacuum_real β U h m)
  change ((starRingEnd ℂ) (vacuum U m)).im=(vacuum U m).im at hh
  rw [Complex.conj_im] at hh
  linarith

theorem vacuum_massive_positive_of_orientation (β:ℝ) (U:Config n) (h:gaugeDensity β U≠0)
    (m:ℝ) (hm:0<m) (hm1:m≤1)
    (hc:0<(pfaffianOrdered (slotCount n) (orderedMatrix (charge (n:=n)))).re) : 0<(vacuum U m).re := by
  let f : ℝ→ℝ := fun m=>(vacuum U m).re
  have hf : Continuous f := Complex.continuous_re.comp (vacuum_mass_continuous U)
  have h1 : 0<f 1 := by simpa [f,vacuum,majoranaMatrix,massive] using hc
  have hcn : pfaffianOrdered (slotCount n) (orderedMatrix (charge (n:=n)))≠0 := by
    intro hv
    rw [hv,Complex.zero_re] at hc
    exact (lt_irrefl 0 hc)
  apply real_interval_positive f hf h1 _ m hm hm1
  intro t ht ht1 hf0
  have hn := vacuum_massive_nonzero β U h t ht ht1 hcn
  apply hn
  apply Complex.ext
  · exact hf0
  · exact vacuum_im_zero β U h t

theorem vacuum_massless_nonnegative_of_orientation (β:ℝ) (U:Config n) (h:gaugeDensity β U≠0)
    (hc:0<(pfaffianOrdered (slotCount n) (orderedMatrix (charge (n:=n)))).re) : 0<(vacuum U 0).re ∨ (vacuum U 0).re=0 := by
  let f : ℝ→ℝ := fun m=>(vacuum U m).re
  have hf : Continuous f := Complex.continuous_re.comp (vacuum_mass_continuous U)
  have hs : Set.Ioc (0:ℝ) 1 ⊆ f ⁻¹' Set.Ici 0 := by
    intro t ht
    exact (vacuum_massive_positive_of_orientation β U h t ht.1 ht.2 hc).le
  have hh := closure_minimal hs (isClosed_Ici.preimage hf)
  have h0 : (0:ℝ)∈closure (Set.Ioc (0:ℝ) 1) := by rw [closure_Ioc (by norm_num: (0:ℝ)≠1)]; norm_num
  have hz : 0≤f 0 := hh h0
  exact lt_or_eq_of_le hz |>.elim Or.inl (fun h=>Or.inr h.symm)

#print axioms vacuum_mass_continuous
#print axioms vacuum_im_zero
#print axioms vacuum_massive_positive_of_orientation
#print axioms vacuum_massless_nonnegative_of_orientation
#print axioms ordered_mul
#print axioms ordered_transpose
#print axioms ordered_conj
#print axioms slotCount_even
#print axioms pf_congr_even
#print axioms pf_real_even
#print axioms massive_star
#print axioms map_star_transpose
#print axioms charge_real
#print axioms actual_massive_conj_J
#print axioms actual_majorana_conj
#print axioms vacuum_real
#print axioms overlap_complement_norm
#print axioms vacuum_massive_nonzero
end
end XuGap.ActualU2VacuumSign
