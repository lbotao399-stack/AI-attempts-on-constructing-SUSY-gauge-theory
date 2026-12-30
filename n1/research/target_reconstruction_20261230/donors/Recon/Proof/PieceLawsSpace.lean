import Recon.Proof.BoostFamily
import Recon.Proof.MotionVars
import Recon.Proof.NearShift
import Recon.Proof.SpinWords

/-! # The node `PieceLaws`, first part: rotations and translations of space

Both sides of a law are isometries, so it is enough to compare them on the vectors of positive words.
There a law says that two motions of a word agree. -/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology

open MeasureTheory Filter Complex Matrix GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors LatticeDag.FieldNodes

namespace Recon

namespace PieceLaw

variable {Label : Type} [AddCommGroup Label] [Module ℂ Label]

open Near

variable {S : Schwinger Label} {G : Points Label} {o : Ops Label} {A B C D : SL2}

/-- A unitary matrix of determinant one. -/
abbrev Un (A : SL2) : Prop := A.1 ∈ unitaryGroup (Fin 2) ℂ

theorem un_one : Un 1 := (unitaryGroup (Fin 2) ℂ).one_mem

theorem un_cj (h : Un A) : Un (cj A) := Motion.cj_mem h

theorem un_mul (h : Un A) (h' : Un B) : Un (A * B) := (unitaryGroup (Fin 2) ℂ).mul_mem h h'

theorem cj_transpose (A : SL2) : (cj A).1ᵀ = A.1ᴴ := rfl

/-! ## Motions of words -/

theorem turned_one (F : Wd Label) : Turned o 1 1 F F := by
  rw [Turned, List.forall₂_same]
  refine fun p _ => ⟨by rw [show ((1 : SL2), (1 : SL2)) = 1 from rfl, map_one]; rfl, fun x x' e => ?_⟩
  rw [Plane.euc_inj' (show euc x' = euc x by simpa using e)]

theorem turned_unique (hA : Un A) (hB : Un B) {l l' l'' : Wd Label} (h : Turned o A B l l') (h' : Turned o A B l l'') : l' = l'' := by
  obtain ⟨R, hR⟩ := Xi.exists_rotation A B hA hB
  rw [BoostFam.turned_eq hR h, BoostFam.turned_eq hR h']

theorem turned_comp (hA : Un A) (hB : Un B) {l l' l'' : Wd Label} (h : Turned o A B l l') (h' : Turned o C D l' l'') :
    Turned o (C * A) (D * B) l l'' := by
  obtain ⟨R, hR⟩ := Xi.exists_rotation A B hA hB
  induction h generalizing l'' with
  | nil => cases h'; exact .nil
  | @cons p q l l' h _ ih =>
    cases h' with
    | @cons _ r _ l'' h' t =>
      refine .cons ⟨?_, fun x x' e => ?_⟩ (ih t)
      · rw [h'.1, h.1, ← Module.End.mul_apply, ← map_mul]; rfl
      · rw [h'.2 (R x) x' ?_, h.2 x (R x) (hR x)]
        rw [hR, e, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]

/-- A rotation of space keeps the times. -/
theorem turned_positive (hA : Un A) {l l' : Wd Label} (h : Turned o A (cj A) l l') (p : Positive l) : Positive l' := by
  obtain ⟨R, hR⟩ := Xi.exists_rotation A (cj A) hA (un_cj hA)
  have time (x) : R.symm x 0 = x 0 := by
    have := (euclid_spin (B' := cj A) rfl hA (hR (R.symm x))).1
    rw [R.apply_symm_apply] at this; exact this.symm
  have s {f : Test} {x} (hx : x ∈ tsupport (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ R.symm.toContinuousLinearEquiv f)) : R.symm x ∈ tsupport f :=
    FieldNodes.tsupport_preimage f R.symm.continuous hx
  rw [BoostFam.turned_eq hR h]
  refine ⟨⟨fun q hq => ?_, ?_⟩, fun q hq x hx => ?_⟩
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hq
    exact (p.1.1 r hr).comp_homeomorph R.symm.toHomeomorph
  · rw [List.pairwise_map]
    refine p.1.2.imp fun {a b} h x hx y hy => ?_
    rw [← time x, ← time y]; exact h _ (s hx) _ (s hy)
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hq
    rw [← time x]; exact p.2 r hr _ (s hx)

open Classical in
/-- The turned word. -/
def tw (o : Ops Label) (A B : SL2) (F : Wd Label) : Wd Label := if h : Un A ∧ Un B then (exists_turned o A B h.1 h.2 F).choose else F

theorem tw_turned (hA : Un A) (hB : Un B) (F : Wd Label) : Turned o A B F (tw o A B F) := by
  rw [tw, dif_pos ⟨hA, hB⟩]; exact (exists_turned o A B hA hB F).choose_spec

theorem tw_eq (hA : Un A) (hB : Un B) {F F' : Wd Label} (h : Turned o A B F F') : tw o A B F = F' := turned_unique hA hB (tw_turned hA hB F) h

theorem tw_one (F : Wd Label) : tw o 1 1 F = F := tw_eq un_one un_one (turned_one F)

theorem tw_mul (hA : Un A) (hB : Un B) (hC : Un C) (hD : Un D) (F : Wd Label) : tw o C D (tw o A B F) = tw o (C * A) (D * B) F :=
  (tw_eq (un_mul hC hA) (un_mul hD hB) (turned_comp hA hB (tw_turned hA hB F) (tw_turned hC hD _))).symm

theorem tw_positive (hA : Un A) {F : Wd Label} (p : Positive F) : Positive (tw o A (cj A) F) := turned_positive hA (tw_turned hA (un_cj hA) F) p

theorem euc_sub (x y : E4) : euc (x - y) = euc x - euc y := by
  rw [Plane.euc_entries, Plane.euc_entries, Plane.euc_entries]
  ext a b; fin_cases a <;> fin_cases b <;> simp <;> ring

/-- A rotation of a translated word: the vector of the translation is turned. -/
theorem tw_shw (hA : Un A) (hB : Un B) {y y' : E4} (e : euc y' = A.1 * euc y * B.1ᵀ) (F : Wd Label) : tw o A B (shw y F) = shw y' (tw o A B F) := by
  refine tw_eq hA hB ?_
  rw [Turned, shw, shw, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  refine (tw_turned hA hB F).imp fun p q h => ⟨h.1, fun x x' ex => h.2 (x - y) (x' - y') ?_⟩
  rw [euc_sub, euc_sub, ex, e, Matrix.mul_sub, Matrix.sub_mul]

theorem shw_shw (y z : E4) (F : Wd Label) : shw z (shw y F) = shw (y + z) F := by
  rw [shw, shw, shw, List.map_map]
  refine List.map_congr_left fun p _ => Prod.ext rfl (SchwartzMap.ext fun x => ?_)
  change p.2 (x - z - y) = p.2 (x - (y + z))
  rw [sub_sub, add_comm]

theorem shw_zero (F : Wd Label) : shw 0 F = F := by
  have h : (fun p : Label × Test => (p.1, sh 0 p.2)) = id := funext fun p => Prod.ext rfl (SchwartzMap.ext fun x => by
    change p.2 (x - 0) = p.2 x
    rw [sub_zero])
  rw [shw, h, List.map_id]

/-- A translation of space keeps the times. -/
theorem shw_positive (y : Fin 3 → ℝ) {F : Wd Label} (pF : Positive F) : Positive (shw (sp y) F) :=
  ⟨shw_ordered pF.1, fun p hp x hx => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp
    have := pF.2 r hr _ (sh_support hx)
    rwa [PiLp.sub_apply, show sp y 0 = 0 from rfl, sub_zero] at this⟩

theorem sp_add (x y : Fin 3 → ℝ) : sp (x + y) = sp y + sp x := by
  ext i; refine Fin.cases ?_ (fun k => ?_) i <;> simp [sp, add_comm]

theorem sp_cont : Continuous sp := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  refine Fin.cases ?_ (fun k => ?_) i
  · exact continuous_const
  · exact continuous_apply k

/-! ## The Lorentz map of a rotation -/

theorem lorentz_time (h : Un A) (x : E4) : lorentz A x 0 = x 0 := by
  have hu' : A.1ᴴ * A.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp h
  have tr (y : E4) : (mink y).trace = 2 * (y 0 : ℂ) := by
    rw [Plane.mink_entries, Matrix.trace_fin_two_of]; ring
  have := congrArg Matrix.trace (mink_lorentz A x)
  rw [Matrix.trace_mul_cycle, hu', one_mul, tr, tr] at this
  exact_mod_cast mul_left_cancel₀ two_ne_zero this

theorem euc_space {x : E4} (h : x 0 = 0) : euc x = (-I) • mink x := by
  rw [Plane.euc_entries, Plane.mink_entries, h]
  ext a b; fin_cases a <;> fin_cases b <;> apply Complex.ext <;> simp

/-- The vector `(0, y)` is turned by the Lorentz map. -/
theorem euc_lorentz (h : Un A) (y : Fin 3 → ℝ) : euc (sp fun k => lorentz A (sp y) k.succ) = A.1 * euc (sp y) * (cj A).1ᵀ := by
  have e : sp (fun k => lorentz A (sp y) k.succ) = lorentz A (sp y) := by
    ext i; refine Fin.cases ?_ (fun k => ?_) i
    · rw [lorentz_time h]; rfl
    · rfl
  rw [e, euc_space (lorentz_time h _), euc_space (x := sp y) rfl, mink_lorentz, cj_transpose, Matrix.mul_smul, Matrix.smul_mul]

/-! ## From words to all vectors -/

section

variable (K : Space S o)

/-- Two isometries that agree on words are equal. -/
theorem ext_words (U V : K.H ≃ₗᵢ[ℂ] K.H) (h : ∀ F, Positive F → U (K.cls F) = V (K.cls F)) (v : K.H) : U v = V v := by
  have : ((U.toContinuousLinearEquiv : K.H →L[ℂ] K.H)) = V.toContinuousLinearEquiv := by
    refine ContinuousLinearMap.ext_on K.dense ?_
    rintro _ ⟨F, pF, rfl⟩; exact h F pF
  exact congrArg (fun f : K.H →L[ℂ] K.H => f v) this

/-- Isometries that are continuous in a parameter on words are strongly continuous. -/
theorem cont_words {X : Type} [TopologicalSpace X] {s : Set X} (U : X → K.H ≃ₗᵢ[ℂ] K.H)
    (h : ∀ F, Positive F → ContinuousOn (fun x => U x (K.cls F)) s) (v : K.H) : ContinuousOn (fun x => U x v) s := by
  have sp (w) (hw : w ∈ Submodule.span ℂ (K.cls '' {F | Positive F})) : ContinuousOn (fun x => U x w) s := by
    induction hw using Submodule.span_induction with
    | mem w hw => obtain ⟨F, pF, rfl⟩ := hw; exact h F pF
    | zero => simpa only [map_zero] using continuousOn_const
    | add a b _ _ ha hb => simpa only [map_add] using! ha.add hb
    | smul c a _ ha => simpa only [map_smul] using! ha.const_smul c
  refine continuousOn_of_uniform_approx_of_continuousOn fun u hu => ?_
  obtain ⟨ε, ε0, hε⟩ := Metric.mem_uniformity_dist.mp hu
  obtain ⟨w, hw, d⟩ := Metric.dense_iff.mp K.dense v ε ε0
  refine ⟨fun x => U x w, sp w d, fun x _ => hε ?_⟩
  rw [(U x).dist_map, dist_comm]; exact hw

end

/-! ## The laws -/

variable {K : Space S o} (P : Pieces K)

theorem rot_word (hA : Un A) {F : Wd Label} (pF : Positive F) : P.R A (K.cls F) = K.cls (tw o A (cj A) F) :=
  P.rot A F _ hA pF (tw_turned hA (un_cj hA) F)

theorem space_word (y : Fin 3 → ℝ) {F : Wd Label} (pF : Positive F) : P.Y y (K.cls F) = K.cls (shw (sp y) F) :=
  P.space y F _ pF (shw_moved _ _)

theorem R_mul (hA : Un A) (hC : Un C) (v : K.H) : P.R (A * C) v = P.R A (P.R C v) := by
  refine ext_words K (P.R (A * C)) ((P.R C).trans (P.R A)) (fun F pF => ?_) v
  change _ = P.R A (P.R C _)
  rw [rot_word P (un_mul hA hC) pF, rot_word P hC pF, rot_word P hA (tw_positive hC pF), tw_mul hC (un_cj hC) hA (un_cj hA), cj, map_mul]; rfl

theorem Y_add (x y : Fin 3 → ℝ) (v : K.H) : P.Y (x + y) v = P.Y x (P.Y y v) := by
  refine ext_words K (P.Y (x + y)) ((P.Y y).trans (P.Y x)) (fun F pF => ?_) v
  change _ = P.Y x (P.Y y _)
  rw [space_word P _ pF, space_word P _ pF, space_word P _ (shw_positive y pF), shw_shw, sp_add]

theorem R_Y (hA : Un A) (y : Fin 3 → ℝ) (v : K.H) : P.R A (P.Y y v) = P.Y (fun k => lorentz A (sp y) k.succ) (P.R A v) := by
  refine ext_words K ((P.Y y).trans (P.R A)) ((P.R A).trans (P.Y _)) (fun F pF => ?_) v
  change P.R A (P.Y y _) = P.Y _ (P.R A _)
  rw [space_word P _ pF, rot_word P hA (shw_positive y pF), rot_word P hA pF, space_word P _ (tw_positive hA pF),
    tw_shw hA (un_cj hA) (euc_lorentz hA y)]

/-- The vector of a moved word is continuous in the motion of space. -/
theorem motion_cont (hO : OrbitCont Label) (ax : Axioms S G o) (K : Space S o) {F : Wd Label} (pF : Positive F) :
    ContinuousOn (fun p : SL2 × E4 => K.cls (shw p.2 (tw o p.1 (cj p.1) F))) {p | p.1.1 ∈ unitaryGroup (Fin 2) ℂ ∧ p.2 0 = 0} := by
  refine hO S G o ax K F pF _ fun p hp => ?_
  rw [Rigid, shw, List.forall₂_map_right_iff]
  refine (tw_turned hp (un_cj hp) F).imp fun a b h => ⟨h.1, fun x x' e => ?_⟩
  change b.2 (x' + p.2 - p.2) = _
  rw [add_sub_cancel_right]; exact h.2 x x' e

theorem R_cont (hO : OrbitCont Label) (ax : Axioms S G o) (v : K.H) : ContinuousOn (fun A => P.R A v) {A | A.1 ∈ unitaryGroup (Fin 2) ℂ} := by
  refine cont_words K P.R (fun F pF => ?_) v
  refine ((motion_cont hO ax K pF).comp (f := fun A : SL2 => (A, (0 : E4))) (by fun_prop) fun A hA => ⟨hA, rfl⟩).congr fun A hA => ?_
  change _ = K.cls (shw 0 _)
  rw [shw_zero, rot_word P hA pF]

theorem Y_cont (hO : OrbitCont Label) (ax : Axioms S G o) (v : K.H) : Continuous fun y => P.Y y v := by
  rw [← continuousOn_univ]
  refine cont_words K P.Y (fun F pF => ?_) v
  refine ((motion_cont hO ax K pF).comp (f := fun y : Fin 3 → ℝ => ((1 : SL2), sp y)) (continuous_const.prodMk sp_cont).continuousOn
    fun y _ => ⟨un_one, rfl⟩).congr fun y _ => ?_
  change _ = K.cls (shw (sp y) (tw o 1 (cj 1) F))
  rw [show cj 1 = 1 from map_one _, tw_one, space_word P y pF]

end PieceLaw

end Recon
