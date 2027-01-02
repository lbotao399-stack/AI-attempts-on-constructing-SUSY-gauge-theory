import YM.CF.Spire.Elys
import YM.CF.Matter.Pair
import YM.CF.Brace.Quartz
import YM.CF.Fock.Salary
set_option autoImplicit false
set_option synthInstance.maxSize 8000
noncomputable section
namespace YM.CF.Spire.ConstantAdjoint
open Function Filter Matrix NormedSpace Finset Fock Lat Lattice Rush Cube Scroll SU Drapes Fir Peaks Dial Paige Brace Vault Tulip Tenant Phase
open scoped Matrix.Norms.L2Operator Matrix Topology MatrixOrder BigOperators InnerProductSpace Kronecker
attribute [local instance] opCStarAlgebra

/-! Candidate exact elimination of the native chart phase in the adjoint
specialization. SU.Pair.pairM is literally a constant; thus palt and
postC ignore the auxiliary color frame. We use the actual guarded path
Cane producer, not any gauge-dependent choice of a phase. -/

lemma pair_post_const {N : Side} (x y : Stun N) :
    Dial.postC x = Dial.postC y := by
  rfl

lemma palt_const {N : Side} (x y : Stun N) : palt x = palt y := by
  rfl

lemma openC_adj_zero {N : Side} {j l : ℕ} {e : ℝ} {M : Male}
    (h0 : 0 < e) (Q : PairsB j l e N M)
    (U : Bkg (More N)) (x y : Stun N) (g : Gaze U x y e) :
    openC j l M U x y = 0 := by
  have hpost : post (couple U x y) = post (couple U x x) := by
    unfold post couple
    rw [palt_const y x]
  have hxx : Gaze U x x e := ⟨g.gift,g.hi,g.hi,fun i=>by rw [sub_self,norm_zero]; exact h0⟩
  calc
    openC j l M U x y = openC j l M U x x := by unfold openC; rw [hpost]
    _ = 0 := (Q U x x hxx).2.2.2 rfl

lemma torque_adj_zero {m B b : Side} {j l n c : ℕ} {d a w e p : ℝ}
    (H : CoinG j l c n d a w) (G : Guide B e p d)
    (hm : c≤(CSide m B).val)
    {U : Skin m B} {s : ArrayF m} {X : Sheen m B} {r : Zone} {q : Sq}
    (h : Foil m B e p r s X U) (g : q∈zone r) (M : Male) :
    torque j l n M m B U s X q = 0 := by
  unfold torque
  refine Finset.sum_eq_zero fun i hi=>?_
  exact openC_adj_zero H.posT (H.fresh _ hm M) U _ _
    (rail_g H G h g i (mem_range.mp hi))

lemma lick_adj_zero {m B : Side} {j l n c : ℕ} {d a w e p : ℝ}
    (H : CoinG j l c n d a w) (G : Guide B e p d)
    (hm : c≤(CSide m B).val) {U : Skin m B} {X Y : Sheen m B}
    (h : Guard U e) (hx : Slow U (hook X) p) (hy : Slow U (hook Y) p)
    (M : Male) :
    lick j l n M m B U X Y = 0 := by
  let v := (gets m B U X Y).choose
  have hv := (gets m B U X Y).choose_spec
  have hX := torque_adj_zero H G hm (att_dome hv.1 h hx)
    (stick_in 1 (mem_singleton_self 1)) M
  have hY := torque_adj_zero H G hm (att_dome hv.2 h hy)
    (stick_in 1 (mem_singleton_self 1)) M
  unfold lick hero antler
  change torque j l n M m B U (tailP m B X v) X (stick 1) -
    torque j l n M m B U (tailP m B Y v) Y (stick 1) = 0
  rw [hX,hY,sub_zero]

lemma tread_adj_zero {r b N : Side} {j l n c : ℕ} {d a w e p : ℝ}
    (H : CoinG j l c n d a w) (G : Guide b e p d)
    (hm : c≤N.val) (bars : Bars r b N) {U : Bkg (More N)} {X Y : Stun N}
    (h : Guard U e) (hx : Slow U (hook X) p) (hy : Slow U (hook Y) p)
    (M : Male) :
    tread r b j l n M N bars U X Y = 0 := by
  unfold Bars at bars
  subst N
  rw [tread_at]
  exact lick_adj_zero H G hm h hx hy M

/-- The old native Slow.inter_hop can be sharpened to exact equality for
the adjoint constant donor; no slow-field approximation is used. -/
lemma inter_hop_adj_exact {N : Side} (cut : Site N) (U : Bkg N)
    (v : Site N → Vect) (i : Axis) :
    shift matter U cut i * Cfield v = Cfield v * cc (shift matter U cut i) := by
  unfold Cfield shift
  rw [jump_cc,jump_mul,jump_mul,Equiv.refl_trans,Equiv.trans_refl]
  congr 1
  funext x
  rw [hop_mult]
  rfl

/-- Exact antiunitarity of the original native massless sign projector,
using the native finite-Wilson-kernel band estimate with error zero. -/
lemma projector_pair_exact {N : Side} (cut : Site N) (U : Bkg N)
    (v : Site N → Vect) (hv : ∀ x, ‖v x‖=1)
    (hp : PlaqBound matter U (1/60)) :
    (projector (frame matter U cut).H)*Cfield v =
      Cfield v*cc (projector (frame matter U cut).H) := by
  let W := frame matter U cut
  let G : UNI (Tx N Slot) := ⟨Cfield v,C_unit v hv⟩
  have hi (i) : skewError G (W.inc i) (0+0) := by
    have ht : skewError G (W.T i) 0 := by
      unfold skewError
      change ‖shift matter U cut i*Cfield v-Cfield v*cc (shift matter U cut i)‖ ≤ 0
      rw [inter_hop_adj_exact,sub_self,norm_zero]
    have hx := (skewError.one G).diff (skewError.half (ht.add ht.orth))
    rw [zero_add] at hx
    apply skewError.add hx
    exact (skewError.half (ht.diff ht.orth)).times
      (inter_spin v _ (spinJ_inter i)) (W.gamma_norm _)
  have hb := (skewError.one G).neg.add (skewError.collect _ hi)
  rw [zero_add] at hb
  have he : skewError G W.H (4*(0+0)) :=
    hb.times (inter_spin v _ spinJ_grading) W.chir_norm
  have hp0 := ((band _ _ _ hp).antiunitary G).trans
    (mul_le_mul_of_nonneg_left he (show (0:ℝ)≤16400 by norm_num))
  change ‖(projector W.H)*Cfield v-Cfield v*cc (projector W.H)‖ ≤ 16400*(4*(0+0)) at hp0
  have hz : ‖(projector W.H)*Cfield v-Cfield v*cc (projector W.H)‖ ≤ 0 := by simpa using hp0
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hz)

variable {L m B : Side} {j : ℕ} {o : Odd L.val}
    {Y : Pricing j L o (Thread j)} {e : ℝ} (P : Grasp Y B e)
    (size : P.roundZ≤(CSide m B).val)

lemma cost_adj_zero {U : Skin m B} {X Y : Sheen m B}
    (h : Guard U e) (hx : Slow U (hook X) P.p) (hy : Slow U (hook Y) P.p)
    (M : Male) :
    P.cost m M U X Y=0 := by
  unfold Grasp.cost
  exact tread_adj_zero P.sprawls P.guardV (P.clock.trans size) _ h hx hy M

lemma song_adj_zero {U : Skin m B} {X : Sheen m B}
    (h : Guard U e) (hx : Slow U (hook X) P.p) (M : Male) :
    song m B (P.cost m M) U X=0 := by
  unfold song
  have he : herald m B (P.cost m M) U X = 0 := by
    funext v
    unfold herald
    by_cases hv : law m B U v=0
    · simp [hv]
    · have hn := law_rich m B U v hv
      have hs := starK P.topB P.baseY.1 h hn
      rw [cost_adj_zero P size h hs hx M,mul_zero]
  rw [he,integral_zero]

lemma hum_adj_zero {U : Skin m B} {X : Sheen m B}
    (h : Guard U e) (hx : Slow U (hook X) P.p) (M : Male) :
    hum m B (P.cost m M) U X=0 := by
  unfold hum
  rw [show (∑ i : Sweep (CSide m B),
      payZ i (song m B (P.cost m M) (flashA i U) (fireA i X)))=0 from ?_,mul_zero]
  refine Finset.sum_eq_zero fun i _=>?_
  have hU : Guard (flashA i U) e := keepC (xtra i.charge) (castX i) U e h
  have hX : Slow (flashA i U) (hook (fireA i X)) P.p :=
    swayX (xtra i.charge) (castX i) U X P.p hx
  rw [song_adj_zero P size hU hX M]
  unfold payZ
  cases wageZ i <;> simp

/-- The physical adjoint native raw ket is exactly the normalized
constant-pair filled line, with the native rephasing scalar one.
There is no division by the physical overlap or its Pfaffian. -/
lemma changeM_constant_pair {U : Skin m B} (h : Guard U e) (M : Male)
    (X : Sheen m B) :
    changeM P U M = sized (filled (spar j M U) (postC X)) := by
  let X₀ := starfish m B U (cue_from U).choose
  have hX₀ : Slow U (hook X₀) P.p :=
    starK P.topB P.baseY.1 h (cue_from U).choose_spec
  have hs := song_adj_zero P size h hX₀ M
  have hu := hum_adj_zero P size h hX₀ M
  unfold changeM candle chant rootsD
  change Complex.exp (-zen (hum m B (P.cost m M) U X₀-
    song m B (P.cost m M) U X₀)) •
    sized (Complex.exp (-song m B (P.cost m M) U X₀) • coneP j M U X₀) = _
  rw [hs,hu,sub_zero]
  simp only [zen,Complex.zero_im,Complex.ofReal_zero,mul_zero,neg_zero,
    Complex.exp_zero,one_smul]
  unfold coneP
  rw [pair_post_const X₀ X]


/-- A fixed quaternionic donor has unit norm in its occupied line whenever
the actual projection commutes with that antiunitary. This includes empty,
nonzero-index and accidentally singular physical overlap cases. Only
unitarity of the donor, not invertibility of the overlap, is assumed. -/
lemma filled_pair_unit {I : Type*} [Fintype I] [LinearOrder I]
    {Q C : Op I} (hQ : IsStarProjection Q) (hC : Cᵀ = -C)
    (hu : C ∈ unitary (Op I)) (hr : Q*C=C*cc Q) :
    ‖filled Q C‖ = 1 := by
  have hb : body Q C = Q*C := by
    unfold body
    rw [mul_assoc,←hr,←mul_assoc,hQ.isIdempotentElem.eq]
  have hV : shrinkV Q C = 1 := by
    unfold shrinkV
    rw [hb,star_mul,hQ.isSelfAdjoint.star_eq]
    rw [mul_assoc Q C (star C*Q),←mul_assoc C (star C) Q,hu.2,one_mul,
      hQ.isIdempotentElem.eq]
    abel
  have he := determinant_filled hQ hC
  rw [hV,Matrix.det_one,norm_one] at he
  apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (by decide : (4:ℕ)≠0)).mp
  rw [←he,one_pow]

/-- Once the physical projector and donor commute quaternionically, the
native chart-free ket is the filled donor itself, not a normalization that
depends on the observable or physical overlap. -/
lemma changeM_filled_pair {U : Skin m B} (h : Guard U e) (M : Male)
    (X : Sheen m B)
    (hr : spar j M U * postC X = postC X * cc (spar j M U)) :
    changeM P U M = filled (spar j M U) (postC X) := by
  rw [changeM_constant_pair P size h M X]
  have hp := (P.broadness _ size M).projection _ h
  have hs := starC (hook X ∘ node) (fun _=>hookN ..)
  have hu := C_unit (hook X ∘ node) (fun _=>hookN ..)
  have hunit : postC X ∈ unitary (Op (Single (CSide m B))) := by
    unfold postC spotC
    unfold portW
    apply Matrix.mem_unitaryGroup_iff.mpr
    rw [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_submatrix,
      ←Matrix.submatrix_mul_equiv,←Matrix.star_eq_conjTranspose,hu.2,Matrix.submatrix_one_equiv]
  have hn := filled_pair_unit hp hs hunit hr
  unfold sized
  rw [hn,Complex.ofReal_one,inv_one,one_smul]


/-- The exact physical one-block massless sign donor is already
quaternionic in the actual native repaired/raw guarded field; no new
source assumption is supplied to changeM_filled_pair. -/
lemma physical_changeM_exact {U : Skin m B} (h : Guard U e) (X : Sheen m B) :
    changeM P U Vale.babyM = filled (spar j Vale.babyM U) (postC X) := by
  have H := projector_pair_exact (anticut (CSide m B)) (links U)
    (hook X ∘ node) (fun _=>hookN ..) (plaq_lens P.baseY h)
  have hp := Brace.frame_init P.topB P.baseY (P.couture size Brace.firstM) h
  have hP : spar j Vale.babyM U =
    portW (helix _).symm (projector (frame matter (links U) (anticut (CSide m B))).H) := by
    change spar j Brace.firstM U = _
    exact hp
  apply changeM_filled_pair P size h Vale.babyM X
  rw [hP]
  unfold postC spotC
  have hc (A : Op (Mind m B)) :
      cc (portW (helix _).symm A) = portW (helix _).symm (cc A) := rfl
  rw [hc]
  unfold portW
  rw [←Matrix.submatrix_mul_equiv,←Matrix.submatrix_mul_equiv,H]

end YM.CF.Spire.ConstantAdjoint
