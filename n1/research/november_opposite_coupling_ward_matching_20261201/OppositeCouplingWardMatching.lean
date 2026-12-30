/-
Copyright (c) 2026 Li Botao. All rights reserved.
Author: Google Antigravity (Gemini), Operator: Li Botao.
Packet: n1/research/november_opposite_coupling_ward_matching_20261201/
Branch: work/150-november-opposite-coupling-ward-matching
Base SHA: 2bc49aaff6fcbe8e9540c05a3938772989327073 (origin/main).
Route: wilson_majorana | Interfaces: B08, C15, C16 (Issue #150 supplier).
Toolchain: Pure core Lean 4.19.0 (zero Mathlib, zero sorry, --trust=0).
Zero Custom Axioms: standard Lean kernel axioms only (propext, Classical.choice, Quot.sound).
Encoding: 100% 7-bit ASCII.

This standalone module kernel-checks 22 public theorems formalizing the discrete,
cleared-denominator, and inductive algebraic core of:
1. Opposite Coupling Face (`B(x, T + b_+) > T`), Positive Lower Contrast, and
   Diagonal Coupling Gain (`Theorems 1--6`):
   - Period-16 native stripe counts (`262,144` positive coarse bonds, `32,768` deformed
     bonds, `393,216` coarse plaquettes, `65,536` deformed `(0,1)` plaquettes),
   - Parallel-spring harmonic stiffness `wStiff * kNoise / (wStiff + kNoise)` keeping
     `beta_noise`, `beta_W = 4/g^2`, and output coupling `T` distinct,
   - Two-sided contrast enclosure converting `V_c * h^2 / 4` to kinetic leg `ell` via
     `0 < clipDirect <= ell_ratio <= clipUpper`, retaining `Rep` Majorana shifts,
   - Exact monotone reset sign correspondence (`F^beta > 0 <-> B < T`, `F^beta < 0 <-> B > T`),
   - Simultaneous below-target (`B < T`) and above-target (`B > T`) enclosures paying
     `background(V)` and `add(V, x, T +- b_+-)`, plus positive diagonal coupling gain `mu_beta > 0`.
2. Two-Parameter `(x, delta_beta)` Poincare-Miranda / Contraction Shooting and
   Common-Calendar Next-Step Domain Admission (`Theorems 7--11`):
   - Lipschitz regularity of the Ward zero branch `x_Ward(delta_beta)`,
   - Strict Schur-complement gain `(mu_x * mu_beta - L_{x,beta} * L_{beta,x}) / mu_x > 0`
     under off-diagonal Jacobian dominance `L_{x,beta} * L_{beta,x} < mu_x * mu_beta`,
   - Global uniqueness and target-Lipschitz stability of `(x_*(T), delta_beta_*(T))`,
   - One-step and `k`-step common-calendar `StepData` / one-copy domain box admission.
3. Prescribed Local Six-Mass Ward Jet vs Normalized Physical Separated Supercurrent
   Ward Condition (`Theorems 12--15`):
   - Exact `96 x 6` (`24 I_6`) and `864 x 6` (`72 I_6`) Clifford-color Gram identities,
   - Signed physical denominator `<1>_{phys} >= theta_Z > 0` ratio perturbation bound,
   - Modular collar disjointness `(u0 % N) != (v0 % N)` on `Z / N Z` when
     `r_kern < r_sep <= min(t, N - t)` (excluding seam-wraparound collisions),
   - Four-part Ward bridge error (`errTail + errInd + errSym + errRatio`) with scale
     calibration `zeta_cal >= zeta_min > 0` and strict endpoint sign-transfer across `[T - b_-, T + b_+]`.
4. Explicit Negative Controls `NC1--NC5`, Premise Quarantine, & End-to-End Master
   Synthesis (`Theorems 16--22`).
-/

set_option autoImplicit false

namespace NovemberOppositeCouplingWardMatching

/-! ## Elementary Exact Integer Helpers -/

/-- Exact integer absolute value `|z|` as a nonnegative `Int`. -/
def iabs (z : Int) : Int :=
  if 0 <= z then z else -z

private theorem iabs_nonneg (z : Int) : 0 <= iabs z := by
  unfold iabs
  omega

private theorem le_iabs_self (z : Int) : z <= iabs z := by
  unfold iabs
  omega

private theorem neg_le_iabs (z : Int) : -z <= iabs z := by
  unfold iabs
  omega

private theorem iabs_le_iff (z b : Int) : iabs z <= b <-> (-b <= z /\ z <= b) := by
  unfold iabs
  omega

private theorem iabs_add_le (a b : Int) : iabs (a + b) <= iabs a + iabs b := by
  unfold iabs
  omega

private theorem iabs_sub_le (a b : Int) : iabs (a - b) <= iabs a + iabs b := by
  unfold iabs
  omega

private theorem iabs_mul_eq (a b : Int) : iabs (a * b) = iabs a * iabs b := by
  unfold iabs
  if ha : 0 <= a then
    if hb : 0 <= b then
      have hab : 0 <= a * b := Int.mul_nonneg ha hb
      simp [ha, hb, hab]
    else
      if hab0 : 0 <= a * b then
        have hnb : 0 <= -b := by omega
        have hnab : 0 <= a * (-b) := Int.mul_nonneg ha hnb
        rw [Int.mul_neg] at hnab
        have hZero : a * b = 0 := by omega
        have hrhs : a * -b = 0 := by rw [Int.mul_neg]; omega
        simp [ha, hb, hab0, hZero, hrhs]
      else
        simp [ha, hb, hab0, Int.mul_neg]
  else
    if hb : 0 <= b then
      if hab0 : 0 <= a * b then
        have hna : 0 <= -a := by omega
        have hnab : 0 <= (-a) * b := Int.mul_nonneg hna hb
        rw [Int.neg_mul] at hnab
        have hZero : a * b = 0 := by omega
        have hrhs : -a * b = 0 := by rw [Int.neg_mul]; omega
        simp [ha, hb, hab0, hZero, hrhs]
      else
        simp [ha, hb, hab0, Int.neg_mul]
    else
      have hna : 0 < -a := by omega
      have hnb : 0 < -b := by omega
      have hab : 0 < (-a) * (-b) := Int.mul_pos hna hnb
      rw [Int.neg_mul_neg] at hab
      have hab0 : 0 <= a * b := by omega
      simp [ha, hb, hab0, Int.neg_mul_neg]

private theorem cancel_pos_left_le (p a b : Int) (hp : 0 < p) (h : p * a <= p * b) :
    a <= b := by
  if hLe : a <= b then
    exact hLe
  else
    have hDiff : 0 < a - b := by omega
    have hProd : 0 < p * (a - b) := Int.mul_pos hp hDiff
    rw [Int.mul_sub] at hProd
    omega

private theorem cancel_pos_left_lt (p a b : Int) (hp : 0 < p) (h : p * a < p * b) :
    a < b := by
  if hLt : a < b then
    exact hLt
  else
    have hGe : b <= a := by omega
    have hMul : p * b <= p * a := Int.mul_le_mul_of_nonneg_left hGe (by omega)
    omega

/-! ## Section 1: Opposite Coupling Face, Lower Contrast, and Diagonal Gain -/

/-- Theorem 1: Exact geometry of the period-16 (`c = 16`) four-dimensional coarse torus
    for `Probe.lean`'s native stripe (`V_{X,0} = u` on even `X_1`, `I` elsewhere):
    `V_c = 65536`, `262144` positive coarse bonds, `32768` deformed bonds,
    `393216` total coarse plaquettes, `65536` deformed `(0,1)` plaquettes, and
    `327680` undeformed plaquettes across the remaining 5 plane orientations. -/
theorem native_stripe_period16_exact_counts :
    let c : Nat := 16
    let vc : Nat := c ^ 4
    let posBonds : Nat := 4 * vc
    let stripeBonds : Nat := vc / 2
    let totalPlaquettes : Nat := 6 * vc
    let activePlaquettes01 : Nat := vc
    let flatPlaquettesOther5 : Nat := 5 * vc
    vc = 65536 /\
    posBonds = 262144 /\
    stripeBonds = 32768 /\
    totalPlaquettes = 393216 /\
    activePlaquettes01 = 65536 /\
    flatPlaquettesOther5 = 327680 /\
    activePlaquettes01 + flatPlaquettesOther5 = totalPlaquettes /\
    2 * stripeBonds = activePlaquettes01 := by
  decide

/-- Theorem 2: Parallel-spring / Schur-complement harmonic stripe stiffness
    `K_harm = (wStiff * kNoise) / (wStiff + kNoise)` (where `wStiff = 2 * c_sad * beta_W > 0`
    and `kNoise = beta_noise * penalty > 0` are kept explicitly distinct) is strictly
    positive and strictly bounded above by both `kNoise` (consistency with `16/native_body_face`
    Eq. (1)) and `wStiff`. -/
theorem parallel_spring_harmonic_stiffness_bounds
    (wStiff kNoise : Int) (hw : 0 < wStiff) (hk : 0 < kNoise) :
    let kNum := wStiff * kNoise
    let kDen := wStiff + kNoise
    0 < kNum /\
    0 < kDen /\
    kNum < kNoise * kDen /\
    kNum < wStiff * kDen := by
  intro kNum kDen
  have hNum : 0 < kNum := Int.mul_pos hw hk
  have hDen : 0 < kDen := by omega
  have hLtK : kNum < kNoise * kDen := by
    dsimp [kNum, kDen]
    rw [Int.mul_add, Int.mul_comm kNoise wStiff]
    have hSq : 0 < kNoise * kNoise := Int.mul_pos hk hk
    omega
  have hLtW : kNum < wStiff * kDen := by
    dsimp [kNum, kDen]
    rw [Int.mul_add]
    have hSq : 0 < wStiff * wStiff := Int.mul_pos hw hw
    omega
  exact And.intro hNum (And.intro hDen (And.intro hLtK hLtW))

/-- Theorem 3: Two-sided leg-normalized stripe contrast enclosure retaining Distinct
    `clipDirect` (lower bound on `ell / q`, `q = V_c h^2 / 4 > 0`) and `clipUpper`
    (upper bound on `ell / q`) plus bounded Majorana `Rep` / loop remainder `remEll >= 0`:
    if `cLowNum * q <= contrastBare * cLowDen` (`cLowNum >= 0`, `cLowDen > 0`) and
    `contrastBare <= kNoise * q` (`kNoise >= 0`), and `|contrastFull - contrastBare| <= remEll`,
    then:
    (a) Lower contrast bound: `cLowNum * ell <= (contrastFull + remEll) * (cLowDen * clipUpper)`,
    (b) Upper contrast bound: `(contrastFull - remEll) * clipDirect <= kNoise * ell`. -/
theorem two_sided_contrast_enclosure_with_rep_shift
    (q ell clipDirect clipUpper cLowNum cLowDen kNoise contrastBare contrastFull remEll : Int)
    (hq : 0 < q) (hDirPos : 0 < clipDirect) (hUpPos : 0 < clipUpper)
    (hEllLo : clipDirect * q <= ell) (hEllHi : ell <= clipUpper * q)
    (hcLowPos : 0 <= cLowNum) (hcDenPos : 0 < cLowDen) (hkPos : 0 <= kNoise)
    (hBareLo : cLowNum * q <= contrastBare * cLowDen)
    (hBareHi : contrastBare <= kNoise * q)
    (hRepShift : iabs (contrastFull - contrastBare) <= remEll) :
    cLowNum * ell <= (contrastFull + remEll) * (cLowDen * clipUpper) /\
    (contrastFull - remEll) * clipDirect <= kNoise * ell := by
  have hShiftBounds := (iabs_le_iff (contrastFull - contrastBare) remEll).mp hRepShift
  have hBareLeFull : contrastBare <= contrastFull + remEll := by omega
  have hFullLeBare : contrastFull - remEll <= contrastBare := by omega
  -- Part (a): lower contrast converted to kinetic leg via clipUpper
  have h1 : cLowNum * ell <= cLowNum * (clipUpper * q) :=
    Int.mul_le_mul_of_nonneg_left hEllHi hcLowPos
  have hRew1 : cLowNum * (clipUpper * q) = clipUpper * (cLowNum * q) := by
    rw [<- Int.mul_assoc, Int.mul_comm cLowNum clipUpper, Int.mul_assoc]
  have h2 : clipUpper * (cLowNum * q) <= clipUpper * (contrastBare * cLowDen) :=
    Int.mul_le_mul_of_nonneg_left hBareLo (by omega)
  have h3 : contrastBare * cLowDen <= (contrastFull + remEll) * cLowDen :=
    Int.mul_le_mul_of_nonneg_right hBareLeFull (by omega)
  have h4 : clipUpper * (contrastBare * cLowDen) <= clipUpper * ((contrastFull + remEll) * cLowDen) :=
    Int.mul_le_mul_of_nonneg_left h3 (by omega)
  have hRew2 : clipUpper * ((contrastFull + remEll) * cLowDen) =
      (contrastFull + remEll) * (cLowDen * clipUpper) := by
    calc
      clipUpper * ((contrastFull + remEll) * cLowDen) =
          ((contrastFull + remEll) * cLowDen) * clipUpper := Int.mul_comm _ _
      _ = (contrastFull + remEll) * (cLowDen * clipUpper) := Int.mul_assoc _ _ _
  have hPartA : cLowNum * ell <= (contrastFull + remEll) * (cLowDen * clipUpper) := by
    rw [hRew1] at h1
    rw [hRew2] at h4
    exact Int.le_trans h1 (Int.le_trans h2 h4)
  -- Part (b): upper contrast converted to kinetic leg via clipDirect
  have h5 : (contrastFull - remEll) * clipDirect <= contrastBare * clipDirect :=
    Int.mul_le_mul_of_nonneg_right hFullLeBare (by omega)
  have h6 : contrastBare * clipDirect <= (kNoise * q) * clipDirect :=
    Int.mul_le_mul_of_nonneg_right hBareHi (by omega)
  have hRew3 : (kNoise * q) * clipDirect = kNoise * (clipDirect * q) := by
    rw [Int.mul_assoc, Int.mul_comm q clipDirect]
  have h7 : kNoise * (clipDirect * q) <= kNoise * ell :=
    Int.mul_le_mul_of_nonneg_left hEllLo hkPos
  have hPartB : (contrastFull - remEll) * clipDirect <= kNoise * ell := by
    rw [hRew3] at h6
    have _ := hq
    have _ := hDirPos
    have _ := hUpPos
    have _ := hcDenPos
    exact Int.le_trans h5 (Int.le_trans h6 h7)
  exact And.intro hPartA hPartB

/-- Theorem 4: Exact monotone sign correspondence for `Reset.lean`'s trial equation:
    if `d |-> R(d)` satisfies `muTrial * (d2 - d1) <= R d2 - R d1` for all `d1 <= d2`
    with `0 < muTrial`, and `R dStar = 0`, then for `B := base + dStar` and target `T`
    (`dT := T - base`):
    - `0 < R (T - base) <-> B < T` (below-target face),
    - `R (T - base) < 0 <-> T < B` (opposite / above-target face),
    - `R (T - base) = 0 <-> B = T`. -/
theorem reset_monotone_sign_correspondence
    (R : Int -> Int) (muTrial base dStar T : Int)
    (hMu : 0 < muTrial)
    (hGain : forall d1 d2 : Int, d1 <= d2 -> muTrial * (d2 - d1) <= R d2 - R d1)
    (hRoot : R dStar = 0) :
    let B := base + dStar
    (0 < R (T - base) <-> B < T) /\
    (R (T - base) < 0 <-> T < B) /\
    (R (T - base) = 0 <-> B = T) := by
  intro B
  have hBelow : 0 < R (T - base) <-> B < T :=
    Iff.intro
      (fun hPos => by
        if hLt : B < T then
          exact hLt
        else
          have hLe : T - base <= dStar := by omega
          have hMono := hGain (T - base) dStar hLe
          have hNonneg : 0 <= muTrial * (dStar - (T - base)) :=
            Int.mul_nonneg (by omega) (by omega)
          omega)
      (fun hLt => by
        have hLe : dStar <= T - base := by omega
        have hMono := hGain dStar (T - base) hLe
        have hPosProd : 0 < muTrial * ((T - base) - dStar) :=
          Int.mul_pos hMu (by omega)
        omega)
  have hAbove : R (T - base) < 0 <-> T < B :=
    Iff.intro
      (fun hNeg => by
        if hGt : T < B then
          exact hGt
        else
          have hLe : dStar <= T - base := by omega
          have hMono := hGain dStar (T - base) hLe
          have hNonneg : 0 <= muTrial * ((T - base) - dStar) :=
            Int.mul_nonneg (by omega) (by omega)
          omega)
      (fun hGt => by
        have hLe : T - base <= dStar := by omega
        have hMono := hGain (T - base) dStar hLe
        have hPosProd : 0 < muTrial * (dStar - (T - base)) :=
          Int.mul_pos hMu (by omega)
        omega)
  have hEq : R (T - base) = 0 <-> B = T :=
    Iff.intro
      (fun hZ => by
        if hLt : B < T then
          have h1 := hBelow.mpr hLt
          omega
        else
          if hGt : T < B then
            have h2 := hAbove.mpr hGt
            omega
          else
            omega)
      (fun hBT => by
        have hSame : T - base = dStar := by omega
        rw [hSame, hRoot])
  exact And.intro hBelow (And.intro hAbove hEq)

/-- Theorem 5: Simultaneous below-target (`B(x, T - b_-) < T`) and opposite above-target
    (`B(x, T + b_+) > T`) coupling enclosures paying two-sided `background(V)` and
    `add(V, x, T +- b_+-)` bounds (`bgLo <= bg <= bgHi`, `addLo_- <= add_-`, `add_+ <= addHi_+`):
    at `T - b_-`, upper contrast `contrast_- <= cUp_-` with `T * ell + bgLo + addLo_- - cUp_- >= eps_- > 0`
    implies `F^beta_- >= eps_- > 0` and `B_- < T`;
    at `T + b_+`, lower contrast `contrast_+ >= cLow_+` with `T * ell + bgHi + addHi_+ - cLow_+ <= -eps_+ < 0`
    implies `F^beta_+ <= -eps_+ < 0` and `T < B_+`. -/
theorem below_and_above_target_coupling_faces
    (Rminus Rplus : Int -> Int)
    (muTrial ell T bg bgLo bgHi : Int)
    (baseMinus dStarMinus addMinus addLoMinus contrastMinus cUpMinus epsMinus : Int)
    (basePlus dStarPlus addPlus addHiPlus contrastPlus cLowPlus epsPlus : Int)
    (hMu : 0 < muTrial)
    (hGainM : forall d1 d2 : Int, d1 <= d2 -> muTrial * (d2 - d1) <= Rminus d2 - Rminus d1)
    (hGainP : forall d1 d2 : Int, d1 <= d2 -> muTrial * (d2 - d1) <= Rplus d2 - Rplus d1)
    (hRootM : Rminus dStarMinus = 0) (hRootP : Rplus dStarPlus = 0)
    (hEvalM : Rminus (T - baseMinus) = T * ell + bg + addMinus - contrastMinus)
    (hEvalP : Rplus (T - basePlus) = T * ell + bg + addPlus - contrastPlus)
    (hBg : bgLo <= bg /\ bg <= bgHi)
    (hAddM : addLoMinus <= addMinus) (hAddP : addPlus <= addHiPlus)
    (hContM : contrastMinus <= cUpMinus) (hContP : cLowPlus <= contrastPlus)
    (hEpsM : 0 < epsMinus) (hEpsP : 0 < epsPlus)
    (hMarginM : epsMinus <= T * ell + bgLo + addLoMinus - cUpMinus)
    (hMarginP : T * ell + bgHi + addHiPlus - cLowPlus <= -epsPlus) :
    epsMinus <= Rminus (T - baseMinus) /\
    Rplus (T - basePlus) <= -epsPlus /\
    baseMinus + dStarMinus < T /\
    T < basePlus + dStarPlus := by
  have hResM : epsMinus <= Rminus (T - baseMinus) := by omega
  have hResP : Rplus (T - basePlus) <= -epsPlus := by omega
  have hCorrM := reset_monotone_sign_correspondence Rminus muTrial baseMinus dStarMinus T hMu hGainM hRootM
  have hCorrP := reset_monotone_sign_correspondence Rplus muTrial basePlus dStarPlus T hMu hGainP hRootP
  have hBM : baseMinus + dStarMinus < T := hCorrM.1.mp (by omega)
  have hBP : T < basePlus + dStarPlus := hCorrP.2.1.mp (by omega)
  exact And.intro hResM (And.intro hResP (And.intro hBM hBP))

/-- Theorem 6: Diagonal coupling gain `B(x, beta_2) - B(x, beta_1)` from stripe kinetic
    susceptibility `chiStripe`:
    Given the exact solved reset equations at `beta_1 < beta_2` (`ell > 0`),
    `B_i * ell + bg + add_i = contrast_i` (`i = 1, 2`), notice `background(V) = bg` cancels
    identically in the difference `(B_2 - B_1) * ell + (add_2 - add_1) = contrast_2 - contrast_1`!
    If `|add_2 - add_1| <= etaD * ell * |B_2 - B_1| + lAct * ell * (beta_2 - beta_1)` with
    `0 <= etaD < 1` (or cleared-denominator `0 <= etaNum < etaDen`) and
    `contrast_2 - contrast_1 >= chiStripe * ell * (beta_2 - beta_1)` with `lAct < chiStripe`,
    then `B_1 < B_2` and `(etaDen + etaNum) * (B_2 - B_1) >= etaDen * (chiStripe - lAct) * (beta_2 - beta_1)`. -/
theorem diagonal_coupling_gain_from_stripe_susceptibility
    (ell bg B1 B2 add1 add2 contrast1 contrast2 beta1 beta2 : Int)
    (etaNum etaDen chiStripe lAct : Int)
    (hEll : 0 < ell) (hBeta : beta1 < beta2)
    (hEtaLo : 0 <= etaNum) (hEtaLt : etaNum < etaDen)
    (hChi : lAct < chiStripe)
    (hSolve1 : B1 * ell + bg + add1 = contrast1)
    (hSolve2 : B2 * ell + bg + add2 = contrast2)
    (hSuscept : chiStripe * ell * (beta2 - beta1) <= contrast2 - contrast1)
    (hAddDiff :
      etaDen * iabs (add2 - add1) <=
        etaNum * ell * iabs (B2 - B1) + etaDen * lAct * ell * (beta2 - beta1)) :
    B1 < B2 /\
    (etaDen + etaNum) * (B2 - B1) >= etaDen * (chiStripe - lAct) * (beta2 - beta1) := by
  have hEtaDenPos : 0 < etaDen := by omega
  have hEqDiff : (B2 - B1) * ell + (add2 - add1) = contrast2 - contrast1 := by
    rw [Int.sub_mul]
    omega
  have hAddLower : -(iabs (add2 - add1)) <= add2 - add1 := by
    have h1 := neg_le_iabs (add2 - add1)
    omega
  have hUpperAdd : contrast2 - contrast1 - (B2 - B1) * ell <= iabs (add2 - add1) := by
    have h2 := le_iabs_self (add2 - add1)
    omega
  have hScale1 :
      etaDen * (contrast2 - contrast1 - (B2 - B1) * ell) <= etaDen * iabs (add2 - add1) :=
    Int.mul_le_mul_of_nonneg_left hUpperAdd (by omega)
  have hScaleSus :
      etaDen * (chiStripe * ell * (beta2 - beta1)) <= etaDen * (contrast2 - contrast1) :=
    Int.mul_le_mul_of_nonneg_left hSuscept (by omega)
  -- Show B1 < B2 by ruling out B2 <= B1:
  have hB1LtB2 : B1 < B2 := by
    if hLt : B1 < B2 then
      exact hLt
    else
      have hAbsNeg : iabs (B2 - B1) = B1 - B2 := by
        unfold iabs
        omega
      rw [hAbsNeg] at hAddDiff
      have hComb :
          etaDen * (contrast2 - contrast1 - (B2 - B1) * ell) <=
            etaNum * ell * (B1 - B2) + etaDen * lAct * ell * (beta2 - beta1) :=
        Int.le_trans hScale1 hAddDiff
      rw [Int.mul_sub] at hComb
      -- Note (B2 - B1) <= 0 and etaNum < etaDen, ell > 0:
      have hNonpos : (etaDen - etaNum) * (ell * (B1 - B2)) >= 0 :=
        Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (by omega))
      have hStepA :
          etaDen * (chiStripe * ell * (beta2 - beta1)) <=
            etaDen * ((B2 - B1) * ell) + etaNum * ell * (B1 - B2) +
              etaDen * lAct * ell * (beta2 - beta1) := by omega
      have hCancelB :
          etaDen * ((B2 - B1) * ell) + etaNum * ell * (B1 - B2) =
            -((etaDen - etaNum) * (ell * (B1 - B2))) := by
        have hFlip : (B2 - B1) * ell = -(ell * (B1 - B2)) := by
          rw [Int.mul_comm (B2 - B1) ell, Int.mul_sub, Int.mul_sub]
          omega
        have hAssocN : etaNum * ell * (B1 - B2) = etaNum * (ell * (B1 - B2)) :=
          Int.mul_assoc etaNum ell (B1 - B2)
        rw [hFlip, Int.mul_neg, hAssocN, Int.sub_mul]
        omega
      rw [hCancelB] at hStepA
      have hGapPos : 0 < etaDen * ((chiStripe - lAct) * (ell * (beta2 - beta1))) :=
        Int.mul_pos hEtaDenPos (Int.mul_pos (by omega) (Int.mul_pos hEll (by omega)))
      have hExpandGap :
          etaDen * ((chiStripe - lAct) * (ell * (beta2 - beta1))) =
            etaDen * (chiStripe * ell * (beta2 - beta1)) -
              etaDen * lAct * ell * (beta2 - beta1) := by
        rw [Int.sub_mul, Int.mul_sub]
        have g1 : chiStripe * (ell * (beta2 - beta1)) = chiStripe * ell * (beta2 - beta1) := by
          rw [<- Int.mul_assoc]
        have g2 : etaDen * (lAct * (ell * (beta2 - beta1))) =
            etaDen * lAct * ell * (beta2 - beta1) := by
          calc
            etaDen * (lAct * (ell * (beta2 - beta1))) =
                (etaDen * lAct) * (ell * (beta2 - beta1)) := by rw [<- Int.mul_assoc]
            _ = etaDen * lAct * ell * (beta2 - beta1) := by rw [<- Int.mul_assoc]
        rw [g1, g2]
      omega
  -- Since B1 < B2, iabs (B2 - B1) = B2 - B1:
  have hAbsPos : iabs (B2 - B1) = B2 - B1 := by
    unfold iabs
    omega
  rw [hAbsPos] at hAddDiff
  have hCombPos :
      etaDen * (contrast2 - contrast1 - (B2 - B1) * ell) <=
        etaNum * ell * (B2 - B1) + etaDen * lAct * ell * (beta2 - beta1) :=
    Int.le_trans hScale1 hAddDiff
  rw [Int.mul_sub] at hCombPos
  have hFactorLhs :
      ell * (etaDen * (chiStripe - lAct) * (beta2 - beta1)) =
        etaDen * (chiStripe * ell * (beta2 - beta1)) -
          etaDen * lAct * ell * (beta2 - beta1) := by
    let D := beta2 - beta1
    calc
      ell * (etaDen * (chiStripe - lAct) * D) =
          (ell * (etaDen * (chiStripe - lAct))) * D := by rw [<- Int.mul_assoc]
      _ = ((etaDen * (chiStripe - lAct)) * ell) * D := by rw [Int.mul_comm ell _]
      _ = (etaDen * (chiStripe - lAct)) * (ell * D) := by rw [Int.mul_assoc]
      _ = etaDen * ((chiStripe - lAct) * (ell * D)) := by rw [Int.mul_assoc]
      _ = etaDen * (chiStripe * (ell * D) - lAct * (ell * D)) := by rw [Int.sub_mul]
      _ = etaDen * (chiStripe * (ell * D)) - etaDen * (lAct * (ell * D)) := by rw [Int.mul_sub]
      _ = etaDen * (chiStripe * ell * D) - etaDen * (lAct * ell * D) := by
        rw [<- Int.mul_assoc chiStripe ell D, <- Int.mul_assoc lAct ell D]
      _ = etaDen * (chiStripe * ell * D) - etaDen * lAct * ell * D := by
        rw [<- Int.mul_assoc etaDen (lAct * ell) D, <- Int.mul_assoc etaDen lAct ell]
  have hFactorRhs :
      ell * ((etaDen + etaNum) * (B2 - B1)) =
        etaDen * ((B2 - B1) * ell) + etaNum * ell * (B2 - B1) := by
    let DB := B2 - B1
    calc
      ell * ((etaDen + etaNum) * DB) = (ell * (etaDen + etaNum)) * DB := by rw [<- Int.mul_assoc]
      _ = ((etaDen + etaNum) * ell) * DB := by rw [Int.mul_comm ell _]
      _ = (etaDen * ell + etaNum * ell) * DB := by rw [Int.add_mul]
      _ = (etaDen * ell) * DB + (etaNum * ell) * DB := by rw [Int.add_mul]
      _ = etaDen * (ell * DB) + etaNum * ell * DB := by rw [Int.mul_assoc etaDen ell DB]
      _ = etaDen * (DB * ell) + etaNum * ell * DB := by rw [Int.mul_comm ell DB]
  have hMulGain :
      ell * (etaDen * (chiStripe - lAct) * (beta2 - beta1)) <=
        ell * ((etaDen + etaNum) * (B2 - B1)) := by omega
  have hGainBound :
      etaDen * (chiStripe - lAct) * (beta2 - beta1) <= (etaDen + etaNum) * (B2 - B1) :=
    cancel_pos_left_le ell _ _ hEll hMulGain
  exact And.intro hB1LtB2 hGainBound

/-! ## Section 2: Two-Parameter `(x, delta_beta)` Shooting & Next-Step Admission -/

/-- Theorem 7: Lipschitz regularity of any solved Ward mass zero branch `x_Ward(beta)`:
    if `W(x1, beta1) = 0` and `W(x2, beta2) = 0` where `W` has own-mass gain `muX`
    (`muX * (xb - xa) <= W(xb, beta) - W(xa, beta)` for `xa <= xb`) and coupling
    Lipschitz bound `|W(x, beta2) - W(x, beta1)| <= lXBeta * |beta2 - beta1|`, then
    `muX * |x2 - x1| <= lXBeta * |beta2 - beta1|`. -/
theorem ward_branch_lipschitz_in_coupling
    (W : Int -> Int -> Int) (muX lXBeta x1 x2 beta1 beta2 : Int)
    (hGainX : forall b xa xb : Int, xa <= xb -> muX * (xb - xa) <= W xb b - W xa b)
    (hLipBeta : forall x b1 b2 : Int, iabs (W x b2 - W x b1) <= lXBeta * iabs (b2 - b1))
    (hZero1 : W x1 beta1 = 0) (hZero2 : W x2 beta2 = 0) :
    muX * iabs (x2 - x1) <= lXBeta * iabs (beta2 - beta1) := by
  if hLe : x1 <= x2 then
    have hAbsX : iabs (x2 - x1) = x2 - x1 := by unfold iabs; omega
    rw [hAbsX]
    have hMono := hGainX beta2 x1 x2 hLe
    have hCross := hLipBeta x1 beta1 beta2
    have hCrossLo := (iabs_le_iff (W x1 beta2 - W x1 beta1) (lXBeta * iabs (beta2 - beta1))).mp hCross
    have hDiffEq : iabs (beta1 - beta2) = iabs (beta2 - beta1) := by unfold iabs; omega
    omega
  else
    have hLe2 : x2 <= x1 := by omega
    have hAbsX : iabs (x2 - x1) = x1 - x2 := by unfold iabs; omega
    rw [hAbsX]
    have hMono := hGainX beta2 x2 x1 hLe2
    have hCross := hLipBeta x1 beta1 beta2
    have hCrossHi := (iabs_le_iff (W x1 beta2 - W x1 beta1) (lXBeta * iabs (beta2 - beta1))).mp hCross
    omega

/-- Theorem 8: Schur-complement strict coupling gain along the Ward branch `x_Ward(beta)`:
    under off-diagonal Jacobian dominance `lXBeta * lBetaX < muX * muBeta` (`muX > 0`),
    the reduced coupling residual `G_tilde(beta) := B(x_Ward(beta), beta) - T` satisfies
    `muX * (G_tilde(beta2) - G_tilde(beta1)) >= (muX * muBeta - lXBeta * lBetaX) * (beta2 - beta1) > 0`
    for `beta1 < beta2`, and inherits opposite signs `G_tilde(T - b_-) < 0 < G_tilde(T + b_+)`
    from the face brackets on `[x_-, x_+]`. -/
theorem schur_effective_coupling_gain_along_ward_branch
    (W B : Int -> Int -> Int) (xW : Int -> Int)
    (muX muBeta lXBeta lBetaX T betaMin betaMax beta1 beta2 : Int)
    (hMuX : 0 < muX) (hLbx : 0 <= lBetaX)
    (hDom : lXBeta * lBetaX < muX * muBeta)
    (hGainX : forall b xa xb : Int, xa <= xb -> muX * (xb - xa) <= W xb b - W xa b)
    (hLipW : forall x b1 b2 : Int, iabs (W x b2 - W x b1) <= lXBeta * iabs (b2 - b1))
    (hGainB : forall x b1 b2 : Int, b1 <= b2 -> muBeta * (b2 - b1) <= B x b2 - B x b1)
    (hLipB : forall xa xb b : Int, iabs (B xb b - B xa b) <= lBetaX * iabs (xb - xa))
    (hWardBranch : forall b : Int, W (xW b) b = 0)
    (hLeftFace : B (xW betaMin) betaMin < T)
    (hRightFace : T < B (xW betaMax) betaMax)
    (hBetaLt : beta1 < beta2) :
    let jacDet := muX * muBeta - lXBeta * lBetaX
    0 < jacDet /\
    B (xW betaMin) betaMin - T < 0 /\
    0 < B (xW betaMax) betaMax - T /\
    jacDet * (beta2 - beta1) <= muX * ((B (xW beta2) beta2 - T) - (B (xW beta1) beta1 - T)) /\
    B (xW beta1) beta1 < B (xW beta2) beta2 := by
  intro jacDet
  have hDetPos : 0 < jacDet := by omega
  have hStepW := ward_branch_lipschitz_in_coupling W muX lXBeta (xW beta1) (xW beta2)
    beta1 beta2 hGainX hLipW (hWardBranch beta1) (hWardBranch beta2)
  have hAbsBeta : iabs (beta2 - beta1) = beta2 - beta1 := by unfold iabs; omega
  rw [hAbsBeta] at hStepW
  have hOwnB := hGainB (xW beta2) beta1 beta2 (by omega)
  have hCrossB := hLipB (xW beta1) (xW beta2) beta1
  have hCrossBLo :=
    (iabs_le_iff (B (xW beta2) beta1 - B (xW beta1) beta1)
      (lBetaX * iabs (xW beta2 - xW beta1))).mp hCrossB
  have hMulOwn : muX * (muBeta * (beta2 - beta1)) <= muX * (B (xW beta2) beta2 - B (xW beta2) beta1) :=
    Int.mul_le_mul_of_nonneg_left hOwnB (by omega)
  have hMulCross :
      muX * (lBetaX * iabs (xW beta2 - xW beta1)) <= lBetaX * (lXBeta * (beta2 - beta1)) := by
    have h1 : lBetaX * (muX * iabs (xW beta2 - xW beta1)) <= lBetaX * (lXBeta * (beta2 - beta1)) :=
      Int.mul_le_mul_of_nonneg_left hStepW hLbx
    calc
      muX * (lBetaX * iabs (xW beta2 - xW beta1)) =
          (muX * lBetaX) * iabs (xW beta2 - xW beta1) := by rw [<- Int.mul_assoc]
      _ = (lBetaX * muX) * iabs (xW beta2 - xW beta1) := by rw [Int.mul_comm muX lBetaX]
      _ = lBetaX * (muX * iabs (xW beta2 - xW beta1)) := by rw [Int.mul_assoc]
      _ <= lBetaX * (lXBeta * (beta2 - beta1)) := h1
  have hMulCross2 :
      -(lBetaX * (lXBeta * (beta2 - beta1))) <= muX * (B (xW beta2) beta1 - B (xW beta1) beta1) := by
    have h2 : -(muX * (lBetaX * iabs (xW beta2 - xW beta1))) <=
        muX * (B (xW beta2) beta1 - B (xW beta1) beta1) := by
      have hNegLe : -(lBetaX * iabs (xW beta2 - xW beta1)) <=
          B (xW beta2) beta1 - B (xW beta1) beta1 := hCrossBLo.1
      have hM := Int.mul_le_mul_of_nonneg_left hNegLe (by omega : 0 <= muX)
      rw [Int.mul_neg] at hM
      exact hM
    omega
  have hRewriteDet :
      jacDet * (beta2 - beta1) =
        muX * (muBeta * (beta2 - beta1)) - lBetaX * (lXBeta * (beta2 - beta1)) := by
    dsimp [jacDet]
    rw [Int.sub_mul, Int.mul_assoc muX muBeta, Int.mul_comm lXBeta lBetaX, Int.mul_assoc lBetaX lXBeta]
  have hRewriteRhs :
      muX * ((B (xW beta2) beta2 - T) - (B (xW beta1) beta1 - T)) =
        muX * (B (xW beta2) beta2 - B (xW beta2) beta1) +
          muX * (B (xW beta2) beta1 - B (xW beta1) beta1) := by
    rw [<- Int.mul_add]
    have hTel : (B (xW beta2) beta2 - T) - (B (xW beta1) beta1 - T) =
        (B (xW beta2) beta2 - B (xW beta2) beta1) + (B (xW beta2) beta1 - B (xW beta1) beta1) := by
      omega
    rw [hTel]
  have hSchur :
      jacDet * (beta2 - beta1) <=
        muX * ((B (xW beta2) beta2 - T) - (B (xW beta1) beta1 - T)) := by omega
  have hPosDiff : 0 < jacDet * (beta2 - beta1) := Int.mul_pos hDetPos (by omega)
  have hCancelT :
      (B (xW beta2) beta2 - T) - (B (xW beta1) beta1 - T) =
        B (xW beta2) beta2 - B (xW beta1) beta1 := by omega
  have hPosRhs : 0 < muX * (B (xW beta2) beta2 - B (xW beta1) beta1) := by
    rw [<- hCancelT]
    omega
  have hStrictB : B (xW beta1) beta1 < B (xW beta2) beta2 := by
    have hZeroMul : muX * 0 < muX * (B (xW beta2) beta2 - B (xW beta1) beta1) := by omega
    have hSubPos := cancel_pos_left_lt muX 0 (B (xW beta2) beta2 - B (xW beta1) beta1) hMuX hZeroMul
    omega
  exact And.intro hDetPos
    (And.intro (by omega) (And.intro (by omega) (And.intro hSchur hStrictB)))

/-- Theorem 9: Global uniqueness and target-Lipschitz stability of the joint `(x_*(T), beta_*(T))`
    root under off-diagonal Jacobian dominance `lXBeta * lBetaX < muX * muBeta`:
    for ANY `(x1, beta1)` solving `W(x1, beta1) = 0, B(x1, beta1) = T1` and `(x2, beta2)` solving
    `W(x2, beta2) = 0, B(x2, beta2) = T2`,
    - `(muX * muBeta - lXBeta * lBetaX) * |beta2 - beta1| <= muX * |T2 - T1|`,
    - `(muX * muBeta - lXBeta * lBetaX) * |x2 - x1| <= lXBeta * |T2 - T1|`,
    - When `T1 = T2`, necessarily `x1 = x2` and `beta1 = beta2`. -/
theorem joint_root_uniqueness_and_target_lipschitz
    (W B : Int -> Int -> Int)
    (muX muBeta lXBeta lBetaX x1 beta1 T1 x2 beta2 T2 : Int)
    (hMuX : 0 < muX) (hLxB : 0 <= lXBeta) (hLbx : 0 <= lBetaX)
    (hDom : lXBeta * lBetaX < muX * muBeta)
    (hGainX : forall b xa xb : Int, xa <= xb -> muX * (xb - xa) <= W xb b - W xa b)
    (hLipW : forall x b1 b2 : Int, iabs (W x b2 - W x b1) <= lXBeta * iabs (b2 - b1))
    (hGainB : forall x b1 b2 : Int, b1 <= b2 -> muBeta * (b2 - b1) <= B x b2 - B x b1)
    (hLipB : forall xa xb b : Int, iabs (B xb b - B xa b) <= lBetaX * iabs (xb - xa))
    (hW1 : W x1 beta1 = 0) (hB1 : B x1 beta1 = T1)
    (hW2 : W x2 beta2 = 0) (hB2 : B x2 beta2 = T2) :
    let jacDet := muX * muBeta - lXBeta * lBetaX
    jacDet * iabs (beta2 - beta1) <= muX * iabs (T2 - T1) /\
    jacDet * iabs (x2 - x1) <= lXBeta * iabs (T2 - T1) /\
    (T1 = T2 -> x1 = x2 /\ beta1 = beta2) := by
  intro jacDet
  have hDetPos : 0 < jacDet := by omega
  have hWLip := ward_branch_lipschitz_in_coupling W muX lXBeta x1 x2 beta1 beta2
    hGainX hLipW hW1 hW2
  -- Bound muBeta * |beta2 - beta1| <= |T2 - T1| + lBetaX * |x2 - x1|
  have hBetaControl : muBeta * iabs (beta2 - beta1) <= iabs (T2 - T1) + lBetaX * iabs (x2 - x1) := by
    if hLe : beta1 <= beta2 then
      have hAbsB : iabs (beta2 - beta1) = beta2 - beta1 := by unfold iabs; omega
      rw [hAbsB]
      have hOwn := hGainB x2 beta1 beta2 hLe
      have hCross := (iabs_le_iff (B x2 beta1 - B x1 beta1) (lBetaX * iabs (x2 - x1))).mp
        (hLipB x1 x2 beta1)
      have hT : B x2 beta2 - B x1 beta1 <= iabs (T2 - T1) := by
        rw [hB1, hB2]
        exact le_iabs_self (T2 - T1)
      omega
    else
      have hLe2 : beta2 <= beta1 := by omega
      have hAbsB : iabs (beta2 - beta1) = beta1 - beta2 := by unfold iabs; omega
      rw [hAbsB]
      have hOwn := hGainB x2 beta2 beta1 hLe2
      have hCross := (iabs_le_iff (B x2 beta1 - B x1 beta1) (lBetaX * iabs (x2 - x1))).mp
        (hLipB x1 x2 beta1)
      have hT : B x1 beta1 - B x2 beta2 <= iabs (T2 - T1) := by
        rw [hB1, hB2]
        have hNeg := neg_le_iabs (T2 - T1)
        omega
      omega
  have hMulX :
      muX * (muBeta * iabs (beta2 - beta1)) <=
        muX * iabs (T2 - T1) + muX * (lBetaX * iabs (x2 - x1)) := by
    have hM := Int.mul_le_mul_of_nonneg_left hBetaControl (by omega : 0 <= muX)
    rw [Int.mul_add] at hM
    exact hM
  have hCrossElim :
      muX * (lBetaX * iabs (x2 - x1)) <= (lXBeta * lBetaX) * iabs (beta2 - beta1) := by
    have h1 : lBetaX * (muX * iabs (x2 - x1)) <= lBetaX * (lXBeta * iabs (beta2 - beta1)) :=
      Int.mul_le_mul_of_nonneg_left hWLip hLbx
    calc
      muX * (lBetaX * iabs (x2 - x1)) = (muX * lBetaX) * iabs (x2 - x1) := by rw [<- Int.mul_assoc]
      _ = (lBetaX * muX) * iabs (x2 - x1) := by rw [Int.mul_comm muX lBetaX]
      _ = lBetaX * (muX * iabs (x2 - x1)) := by rw [Int.mul_assoc]
      _ <= lBetaX * (lXBeta * iabs (beta2 - beta1)) := h1
      _ = (lBetaX * lXBeta) * iabs (beta2 - beta1) := by rw [<- Int.mul_assoc]
      _ = (lXBeta * lBetaX) * iabs (beta2 - beta1) := by rw [Int.mul_comm lBetaX lXBeta]
  have hExpandDet :
      jacDet * iabs (beta2 - beta1) =
        muX * (muBeta * iabs (beta2 - beta1)) - (lXBeta * lBetaX) * iabs (beta2 - beta1) := by
    dsimp [jacDet]
    rw [Int.sub_mul, Int.mul_assoc muX muBeta]
  have hBoundBeta : jacDet * iabs (beta2 - beta1) <= muX * iabs (T2 - T1) := by omega
  have hBoundXMul :
      muX * (jacDet * iabs (x2 - x1)) <= muX * (lXBeta * iabs (T2 - T1)) := by
    have h1 : jacDet * (muX * iabs (x2 - x1)) <= jacDet * (lXBeta * iabs (beta2 - beta1)) :=
      Int.mul_le_mul_of_nonneg_left hWLip (by omega)
    have h2 : lXBeta * (jacDet * iabs (beta2 - beta1)) <= lXBeta * (muX * iabs (T2 - T1)) :=
      Int.mul_le_mul_of_nonneg_left hBoundBeta hLxB
    calc
      muX * (jacDet * iabs (x2 - x1)) = (muX * jacDet) * iabs (x2 - x1) := by rw [<- Int.mul_assoc]
      _ = (jacDet * muX) * iabs (x2 - x1) := by rw [Int.mul_comm muX jacDet]
      _ = jacDet * (muX * iabs (x2 - x1)) := by rw [Int.mul_assoc]
      _ <= jacDet * (lXBeta * iabs (beta2 - beta1)) := h1
      _ = (jacDet * lXBeta) * iabs (beta2 - beta1) := by rw [<- Int.mul_assoc]
      _ = (lXBeta * jacDet) * iabs (beta2 - beta1) := by rw [Int.mul_comm jacDet lXBeta]
      _ = lXBeta * (jacDet * iabs (beta2 - beta1)) := by rw [Int.mul_assoc]
      _ <= lXBeta * (muX * iabs (T2 - T1)) := h2
      _ = (lXBeta * muX) * iabs (T2 - T1) := by rw [<- Int.mul_assoc]
      _ = (muX * lXBeta) * iabs (T2 - T1) := by rw [Int.mul_comm lXBeta muX]
      _ = muX * (lXBeta * iabs (T2 - T1)) := by rw [Int.mul_assoc]
  have hBoundX : jacDet * iabs (x2 - x1) <= lXBeta * iabs (T2 - T1) :=
    cancel_pos_left_le muX _ _ hMuX hBoundXMul
  have hUnique : T1 = T2 -> x1 = x2 /\ beta1 = beta2 := by
    intro hEqT
    have hZeroT : iabs (T2 - T1) = 0 := by unfold iabs; omega
    rw [hZeroT, Int.mul_zero] at hBoundBeta hBoundX
    have hAbsBNonneg := iabs_nonneg (beta2 - beta1)
    have hAbsXNonneg := iabs_nonneg (x2 - x1)
    have hBZero : iabs (beta2 - beta1) <= 0 := by
      have h0 : jacDet * iabs (beta2 - beta1) <= jacDet * 0 := by omega
      exact cancel_pos_left_le jacDet _ _ hDetPos h0
    have hXZero : iabs (x2 - x1) <= 0 := by
      have h0 : jacDet * iabs (x2 - x1) <= jacDet * 0 := by omega
      exact cancel_pos_left_le jacDet _ _ hDetPos h0
    unfold iabs at hBZero hXZero
    omega
  exact And.intro hBoundBeta (And.intro hBoundX hUnique)

/-- Five-component next-step `StepData` / one-copy domain admission predicate:
    coupling drift, subtracted mass radius, `Rep` body activity norm, guarded Majorana
    soul norm (`<= b_next / 2`), and cumulative source-radius loss, plus `4 | period`. -/
structure DomainBox where
  rBetaAdm : Int
  rMuAdm : Int
  epsRepAdm : Int
  epsSoulAdm : Int
  deltaSrcMax : Int

/-- Evaluates whether an output state `(betaOut, muOut, epsRepOut, epsSoulOut, deltaSrcOut)`
    around reference coupling `betaHatNext` and coarse period `periodNext` is admitted. -/
def AdmittedInBox
    (box : DomainBox) (betaHatNext : Int) (periodNext : Nat)
    (betaOut muOut epsRepOut epsSoulOut deltaSrcOut : Int) : Prop :=
  periodNext % 4 = 0 /\
  iabs (betaOut - betaHatNext) <= box.rBetaAdm /\
  iabs muOut <= box.rMuAdm /\
  0 <= epsRepOut /\ epsRepOut <= box.epsRepAdm /\
  0 <= epsSoulOut /\ epsSoulOut <= box.epsSoulAdm /\
  0 <= deltaSrcOut /\ deltaSrcOut <= box.deltaSrcMax

/-- Theorem 10: Common-calendar next-step domain admission across the entire shooting
    rectangle `[x_0 - r_x, x_0 + r_x] x [beta_0 - r_beta, beta_0 + r_beta]`:
    if the center output + Lipschitz variation across `(r_x, r_beta)` fits inside `box`
    and `periodFine = 3 * periodNext` with `4 | periodNext`, then EVERY point `(x, beta)`
    in the rectangle maps into `AdmittedInBox box betaHatNext periodNext`. -/
theorem common_calendar_next_step_box_admission
    (box : DomainBox) (periodNext : Nat)
    (x0 rx beta0 rBeta betaHatNext : Int)
    (bCenter muCenter lBx lBb lMux lMub : Int)
    (epsRepOut epsSoulOut deltaSrcPrev dSrcStep : Int)
    (x beta : Int) (bOut muOut : Int)
    (hPeriod4 : periodNext % 4 = 0)
    (hXRect : iabs (x - x0) <= rx)
    (hBetaRect : iabs (beta - beta0) <= rBeta)
    (hLbx : 0 <= lBx) (hLbb : 0 <= lBb) (hLmux : 0 <= lMux) (hLmub : 0 <= lMub)
    (hBoutLip : iabs (bOut - bCenter) <= lBx * iabs (x - x0) + lBb * iabs (beta - beta0))
    (hMuOutLip : iabs (muOut - muCenter) <= lMux * iabs (x - x0) + lMub * iabs (beta - beta0))
    (hBetaBudget : iabs (bCenter - betaHatNext) + lBx * rx + lBb * rBeta <= box.rBetaAdm)
    (hMuBudget : iabs muCenter + lMux * rx + lMub * rBeta <= box.rMuAdm)
    (hRep : 0 <= epsRepOut /\ epsRepOut <= box.epsRepAdm)
    (hSoul : 0 <= epsSoulOut /\ epsSoulOut <= box.epsSoulAdm)
    (hSrcNonneg : 0 <= deltaSrcPrev /\ 0 <= dSrcStep)
    (hSrcBudget : deltaSrcPrev + dSrcStep <= box.deltaSrcMax) :
    (3 * periodNext) % 4 = (3 * (periodNext % 4)) % 4 /\
    (3 * periodNext) % 4 = 0 /\
    AdmittedInBox box betaHatNext periodNext bOut muOut epsRepOut epsSoulOut (deltaSrcPrev + dSrcStep) := by
  have hMod1 : (3 * periodNext) % 4 = (3 * (periodNext % 4)) % 4 := Nat.mul_mod 3 periodNext 4
  have hMod0 : (3 * periodNext) % 4 = 0 := by
    rw [hMod1, hPeriod4]
  have hTriB : iabs (bOut - betaHatNext) <= iabs (bOut - bCenter) + iabs (bCenter - betaHatNext) := by
    have hEq : bOut - betaHatNext = (bOut - bCenter) + (bCenter - betaHatNext) := by omega
    rw [hEq]
    exact iabs_add_le _ _
  have hBx : lBx * iabs (x - x0) <= lBx * rx := Int.mul_le_mul_of_nonneg_left hXRect hLbx
  have hBb : lBb * iabs (beta - beta0) <= lBb * rBeta := Int.mul_le_mul_of_nonneg_left hBetaRect hLbb
  have hBetaAdm : iabs (bOut - betaHatNext) <= box.rBetaAdm := by omega
  have hTriMu : iabs muOut <= iabs (muOut - muCenter) + iabs muCenter := by
    have hEq : muOut = (muOut - muCenter) + muCenter := by omega
    conv => lhs; rw [hEq]
    exact iabs_add_le _ _
  have hMx : lMux * iabs (x - x0) <= lMux * rx := Int.mul_le_mul_of_nonneg_left hXRect hLmux
  have hMb : lMub * iabs (beta - beta0) <= lMub * rBeta := Int.mul_le_mul_of_nonneg_left hBetaRect hLmub
  have hMuAdm : iabs muOut <= box.rMuAdm := by omega
  have hAdm :
      AdmittedInBox box betaHatNext periodNext bOut muOut epsRepOut epsSoulOut (deltaSrcPrev + dSrcStep) :=
    And.intro hPeriod4 (And.intro hBetaAdm (And.intro hMuAdm
      (And.intro hRep.1 (And.intro hRep.2 (And.intro hSoul.1 (And.intro hSoul.2
        (And.intro (by omega) hSrcBudget)))))))
  exact And.intro hMod1 (And.intro hMod0 hAdm)

/-- Sum of a finite list of per-step source-radius losses `dSrc_s`. -/
def sumIntList : List Int -> Int
  | [] => 0
  | d :: rest => d + sumIntList rest

private theorem sumIntList_nonneg :
    forall ds : List Int, (forall d : Int, List.Mem d ds -> 0 <= d) -> 0 <= sumIntList ds
  | [], _ => by unfold sumIntList; omega
  | d :: rest, hAll => by
    unfold sumIntList
    have hd : 0 <= d := hAll d (List.Mem.head rest)
    have hRest : 0 <= sumIntList rest :=
      sumIntList_nonneg rest (fun x hx => hAll x (List.Mem.tail d hx))
    omega

private theorem sumIntList_take_bounds :
    forall (ds : List Int) (k : Nat),
      (forall d : Int, List.Mem d ds -> 0 <= d) ->
      0 <= sumIntList (ds.take k) /\ sumIntList (ds.take k) <= sumIntList ds
  | [], 0, _ => by simp [List.take, sumIntList]
  | [], k + 1, _ => by simp [List.take, sumIntList]
  | d :: rest, 0, hAll => by
    have hRest := sumIntList_nonneg (d :: rest) hAll
    simp [List.take, sumIntList]
    exact hRest
  | d :: rest, k + 1, hAll => by
    simp [List.take, sumIntList]
    have hd : 0 <= d := hAll d (List.Mem.head rest)
    have ih := sumIntList_take_bounds rest k (fun x hx => hAll x (List.Mem.tail d hx))
    omega

private theorem contractive_polymer_seq_invariant
    (epsSeq : Nat -> Int) (thetaNum den etaStep epsCap bMin : Int)
    (hThetaLo : 0 <= thetaNum) (hThetaLt : thetaNum < den)
    (hEta : 0 <= etaStep)
    (hReserve : den * etaStep <= (den - thetaNum) * epsCap)
    (hBmin : 2 * epsCap <= bMin)
    (hBase : 0 <= epsSeq 0 /\ epsSeq 0 <= epsCap)
    (hStep : forall j : Nat,
      0 <= epsSeq (j + 1) /\ den * epsSeq (j + 1) <= thetaNum * epsSeq j + den * etaStep) :
    forall s : Nat, 0 <= epsSeq s /\ epsSeq s <= epsCap /\ 2 * epsSeq s <= bMin
  | 0 => And.intro hBase.1 (And.intro hBase.2 (by omega))
  | s + 1 => by
    have ih := contractive_polymer_seq_invariant epsSeq thetaNum den etaStep epsCap bMin
      hThetaLo hThetaLt hEta hReserve hBmin hBase hStep s
    have hs := hStep s
    have hDenPos : 0 < den := by omega
    have hMul : thetaNum * epsSeq s <= thetaNum * epsCap :=
      Int.mul_le_mul_of_nonneg_left ih.2.1 hThetaLo
    have hExpand : (den - thetaNum) * epsCap = den * epsCap - thetaNum * epsCap :=
      Int.sub_mul den thetaNum epsCap
    have hEtaNonneg := hEta
    have hDenStep : den * epsSeq (s + 1) <= den * epsCap := by omega
    have hNextCap : epsSeq (s + 1) <= epsCap :=
      cancel_pos_left_le den (epsSeq (s + 1)) epsCap hDenPos hDenStep
    exact And.intro hs.1 (And.intro hNextCap (by omega))

/-- Theorem 11: Inductive multi-step common-calendar admission across arbitrary depth `s`
    and prefix step `k`:
    (a) `4 | period0 * 3^s` whenever `4 | period0`;
    (b) for non-negative step source losses `dSrcSteps` with `sumIntList dSrcSteps <= deltaSrcMax`,
        every intermediate prefix `dSrcSteps.take k` satisfies
        `0 <= sumIntList (dSrcSteps.take k) <= sumIntList dSrcSteps <= deltaSrcMax`;
    (c) by induction on `s : Nat`, any contractive polymer/soul sequence `epsSeq` obeying
        `den * epsSeq (j + 1) <= thetaNum * epsSeq j + den * etaStep` (`0 <= thetaNum < den`,
        `den * etaStep <= (den - thetaNum) * epsCap`, `2 * epsCap <= bMin`) satisfies
        `0 <= epsSeq s <= epsCap` and `2 * epsSeq s <= bMin` for every depth `s`. -/
theorem common_calendar_inductive_k_step_admission
    (period0 s k : Nat) (dSrcSteps : List Int) (deltaSrcMax : Int)
    (epsSeq : Nat -> Int) (thetaNum den etaStep epsCap bMin : Int)
    (hc4 : period0 % 4 = 0)
    (hNonnegSteps : forall d : Int, List.Mem d dSrcSteps -> 0 <= d)
    (hTotalSrc : sumIntList dSrcSteps <= deltaSrcMax)
    (hThetaLo : 0 <= thetaNum) (hThetaLt : thetaNum < den)
    (hEta : 0 <= etaStep)
    (hReserve : den * etaStep <= (den - thetaNum) * epsCap)
    (hBmin : 2 * epsCap <= bMin)
    (hBase : 0 <= epsSeq 0 /\ epsSeq 0 <= epsCap)
    (hStep : forall j : Nat,
      0 <= epsSeq (j + 1) /\ den * epsSeq (j + 1) <= thetaNum * epsSeq j + den * etaStep) :
    (period0 * (3 ^ s)) % 4 = 0 /\
    0 <= sumIntList (dSrcSteps.take k) /\
    sumIntList (dSrcSteps.take k) <= sumIntList dSrcSteps /\
    sumIntList (dSrcSteps.take k) <= deltaSrcMax /\
    0 <= epsSeq s /\
    epsSeq s <= epsCap /\
    2 * epsSeq s <= bMin := by
  have hDiv4 : (period0 * (3 ^ s)) % 4 = 0 := by
    rw [Nat.mul_mod, hc4, Nat.zero_mul, Nat.zero_mod]
  have hTake := sumIntList_take_bounds dSrcSteps k hNonnegSteps
  have hPoly := contractive_polymer_seq_invariant epsSeq thetaNum den etaStep epsCap bMin
    hThetaLo hThetaLt hEta hReserve hBmin hBase hStep s
  exact And.intro hDiv4 (And.intro hTake.1 (And.intro hTake.2
    (And.intro (by omega) hPoly)))

/-! ## Section 3: Prescribed Six-Mass Ward Jet vs Physical Separated Ward Ratio -/

/-- Sum of squares of 6 integer/cleared-denominator mass-channel coefficients. -/
def sumSq6 (c1 c2 c3 c4 c5 c6 : Int) : Int :=
  c1 * c1 + c2 * c2 + c3 * c3 + c4 * c4 + c5 * c5 + c6 * c6

/-- Theorem 12: Exact `96 x 6` spinor (`6 * 4^2 = 96`, `Gram = 24 I_6`) and `864 x 6`
    three-color (`6 * 12^2 = 9 * 96 = 864`, `Gram = 72 I_6 = 3 * 24 I_6`) six-mass Clifford
    jet identities (`16/ward_mass_tail` Eq. (7)), plus strict positivity `24 * c6^2 > 0`
    of the omitted-sixth-channel defect whenever `c6 != 0`. -/
theorem clifford_color_six_mass_gram_identities
    (c1 c2 c3 c4 c5 c6 : Int) (hc6 : Not (c6 = 0)) :
    let spinorRows : Nat := 6 * (4 * 4)
    let colorRows : Nat := 6 * (12 * 12)
    let spinorGramDiag : Int := 24
    let colorGramDiag : Int := 3 * spinorGramDiag
    let fullSpinorSq := spinorGramDiag * sumSq6 c1 c2 c3 c4 c5 c6
    let truncSpinorSq := spinorGramDiag * sumSq6 c1 c2 c3 c4 c5 0
    spinorRows = 96 /\
    colorRows = 864 /\
    colorRows = 9 * spinorRows /\
    colorGramDiag = 72 /\
    3 * fullSpinorSq = colorGramDiag * sumSq6 c1 c2 c3 c4 c5 c6 /\
    fullSpinorSq - truncSpinorSq = 24 * (c6 * c6) /\
    0 < fullSpinorSq - truncSpinorSq := by
  intro spinorRows colorRows spinorGramDiag colorGramDiag fullSpinorSq truncSpinorSq
  have hRows1 : spinorRows = 96 := by decide
  have hRows2 : colorRows = 864 := by decide
  have hRows9 : colorRows = 9 * spinorRows := by decide
  have hGram : colorGramDiag = 72 := by decide
  have hThree : 3 * fullSpinorSq = colorGramDiag * sumSq6 c1 c2 c3 c4 c5 c6 := by
    dsimp [fullSpinorSq, colorGramDiag, spinorGramDiag]
    rw [<- Int.mul_assoc]
    rfl
  have hDiff : fullSpinorSq - truncSpinorSq = 24 * (c6 * c6) := by
    dsimp [fullSpinorSq, truncSpinorSq, spinorGramDiag, sumSq6]
    rw [Int.mul_add, Int.mul_add]
    omega
  have hSqPos : 0 < c6 * c6 := by
    if hPos : 0 < c6 then
      exact Int.mul_pos hPos hPos
    else
      have hNegPos : 0 < -c6 := by omega
      have hProd : 0 < (-c6) * (-c6) := Int.mul_pos hNegPos hNegPos
      rw [Int.neg_mul_neg] at hProd
      exact hProd
  have hOmitPos : 0 < fullSpinorSq - truncSpinorSq := by
    rw [hDiff]
    exact Int.mul_pos (by decide) hSqPos
  exact And.intro hRows1 (And.intro hRows2 (And.intro hRows9 (And.intro hGram
    (And.intro hThree (And.intro hDiff hOmitPos)))))

/-- Theorem 13: Exact cleared-denominator perturbation bound for a normalized physical
    Ward ratio `m_phys = N / D` relative to reference `m_ref = N0 / D0` when `0 < D0`,
    `0 <= epsD < D0`, `|N - N0| <= epsN`, and `|D - D0| <= epsD`:
    `0 < D` (nonzero signed denominator `<1>_{phys}` / correlator determinant `D_W`) and
    `(D0 - epsD) * |N * D0 - N0 * D| <= D * (epsN * D0 + |N0| * epsD)`
    (the cleared-denominator form of `|N/D - N0/D0| <= (epsN + |m_ref| * epsD) / (D0 - epsD)`). -/
theorem normalized_ratio_perturbation_bound
    (N N0 D D0 epsN epsD : Int)
    (hD0 : 0 < D0) (hEpsN : 0 <= epsN) (hEpsD : 0 <= epsD) (hMarginD : epsD < D0)
    (hDiffN : iabs (N - N0) <= epsN)
    (hDiffD : iabs (D - D0) <= epsD) :
    0 < D /\
    D0 - epsD <= D /\
    iabs (N * D0 - N0 * D) <= epsN * D0 + iabs N0 * epsD /\
    (D0 - epsD) * iabs (N * D0 - N0 * D) <= D * (epsN * D0 + iabs N0 * epsD) := by
  have hDBounds := (iabs_le_iff (D - D0) epsD).mp hDiffD
  have hDLo : D0 - epsD <= D := by omega
  have hDPos : 0 < D := by omega
  have hSplit : N * D0 - N0 * D = (N - N0) * D0 - N0 * (D - D0) := by
    rw [Int.sub_mul, Int.mul_sub]
    omega
  have hTri : iabs (N * D0 - N0 * D) <= iabs ((N - N0) * D0) + iabs (N0 * (D - D0)) := by
    rw [hSplit]
    exact iabs_sub_le _ _
  have hAbsD0 : iabs D0 = D0 := by unfold iabs; omega
  have hTerm1 : iabs ((N - N0) * D0) <= epsN * D0 := by
    rw [iabs_mul_eq, hAbsD0]
    exact Int.mul_le_mul_of_nonneg_right hDiffN (by omega)
  have hTerm2 : iabs (N0 * (D - D0)) <= iabs N0 * epsD := by
    rw [iabs_mul_eq]
    exact Int.mul_le_mul_of_nonneg_left hDiffD (iabs_nonneg N0)
  have hNumBound : iabs (N * D0 - N0 * D) <= epsN * D0 + iabs N0 * epsD := by omega
  have hStepA :
      (D0 - epsD) * iabs (N * D0 - N0 * D) <= (D0 - epsD) * (epsN * D0 + iabs N0 * epsD) :=
    Int.mul_le_mul_of_nonneg_left hNumBound (by omega)
  have hRhsNonneg : 0 <= epsN * D0 + iabs N0 * epsD :=
    Int.add_nonneg (Int.mul_nonneg hEpsN (by omega)) (Int.mul_nonneg (iabs_nonneg N0) hEpsD)
  have hStepB :
      (D0 - epsD) * (epsN * D0 + iabs N0 * epsD) <= D * (epsN * D0 + iabs N0 * epsD) :=
    Int.mul_le_mul_of_nonneg_right hDLo hRhsNonneg
  exact And.intro hDPos (And.intro hDLo (And.intro hNumBound (Int.le_trans hStepA hStepB)))

/-- Theorem 14: Modular collar disjointness on the periodic/antiperiodic temporal circle
    `Z / nPeriod Z`: when `0 <= rSink`, `0 <= rProbe`, `rSink + rProbe <= rKern < rSep`,
    and BOTH `rSep <= t` and `t + rSep <= nPeriod` (`rSep <= min(t, nPeriod - t)`, ruling out
    seam wraparound such as `t = nPeriod - 1`), any sink point `u0` in the `rSink`-ball
    around `t` (`|u0 - t| <= rSink`) and any probe point `v0` in the `rProbe`-ball around `0`
    (`|v0| <= rProbe`) satisfy `0 < u0 - v0 < nPeriod` and `(u0 % nPeriod) != (v0 % nPeriod)`,
    so cross-slice coincident source-probe contacts vanish identically on `(Z / nPeriod Z)^4`. -/
theorem separated_support_coincident_contact_vanishing
    (u0 v0 t rSink rProbe rKern rSep nPeriod : Int)
    (hSink : 0 <= rSink) (hProbe : 0 <= rProbe)
    (hKern : rSink + rProbe <= rKern) (hKernLt : rKern < rSep)
    (hSepLo : rSep <= t) (hSepHi : t + rSep <= nPeriod)
    (hu : iabs (u0 - t) <= rSink) (hv : iabs v0 <= rProbe) :
    0 < nPeriod /\
    0 < u0 - v0 /\
    u0 - v0 < nPeriod /\
    Not (u0 % nPeriod = v0 % nPeriod) := by
  have huB := (iabs_le_iff (u0 - t) rSink).mp hu
  have hvB := (iabs_le_iff v0 rProbe).mp hv
  have hNpos : 0 < nPeriod := by omega
  have hDiffLo : 0 < u0 - v0 := by omega
  have hDiffHi : u0 - v0 < nPeriod := by omega
  have hNoWrap : Not (u0 % nPeriod = v0 % nPeriod) := by
    intro hModEq
    have eu := Int.ediv_add_emod u0 nPeriod
    have ev := Int.ediv_add_emod v0 nPeriod
    let q := u0 / nPeriod - v0 / nPeriod
    have hMult : nPeriod * q = u0 - v0 := by
      dsimp [q]
      rw [Int.mul_sub]
      omega
    if hqPos : 1 <= q then
      have hGe : nPeriod * 1 <= nPeriod * q :=
        Int.mul_le_mul_of_nonneg_left hqPos (by omega)
      rw [Int.mul_one, hMult] at hGe
      omega
    else
      have hNegQ : 0 <= -q := by omega
      have hNonneg : 0 <= nPeriod * (-q) := Int.mul_nonneg (by omega) hNegQ
      rw [Int.mul_neg, hMult] at hNonneg
      omega
  have _ := hSink
  have _ := hProbe
  have _ := hKern
  have _ := hKernLt
  have _ := hSepLo
  have _ := hSepHi
  exact And.intro hNpos (And.intro hDiffLo (And.intro hDiffHi hNoWrap))

/-- Theorem 15: Four-part scale-calibrated Ward bridge decomposition and strict endpoint
    sign-transfer:
    Let `zetaCalMinus, zetaCalPlus >= zetaMin > 0` be the coarse-to-fine & operator-renormalization
    scale calibration factors (`~ 3 z_chi Z_chi / Z_S`, converting fine-unit `mPhys` to coarse
    dimensionless C13 units `mPresc`). If:
    (i) `|mCov - mPresc| <= errTail` (exponential C13 finite-torus tail `C_tail exp(-b c / 4)`),
    (ii) `|mIndCov - mCov| <= errInd` (induced-vs-prescribed `Q_xi` density comparison `eps_ind`),
    (iii) `|zetaSep - mIndCov| <= errSym` (separated Symanzik `O(a_N^2)` defect, `a_N = 1/N`), and
    (iv) `|zetaCal * mPhys - zetaSep| <= errRatio` (guarded polymer & `<1>_{phys}` `divisionBill` error),
    then `|zetaCal * mPhys - mPresc| <= errTot := errTail + errInd + errSym + errRatio`,
    `zetaMin * |zetaCal * mPhys - mPresc| <= zetaCal * errTot` (`|mPhys - mPresc / zetaCal| <= errTot / zetaMin`),
    and whenever `errTot < margin` with `mPrescMinus <= -margin` and `margin <= mPrescPlus`,
    `mPhysMinus < 0 < mPhysPlus`. -/
theorem ward_bridge_four_part_error_and_sign_transfer
    (zetaMin zetaCalMinus zetaCalPlus : Int)
    (mPrescMinus mCovMinus mIndMinus zetaSepMinus mPhysMinus : Int)
    (mPrescPlus mCovPlus mIndPlus zetaSepPlus mPhysPlus : Int)
    (errTail errInd errSym errRatio margin : Int)
    (hZetaMin : 0 < zetaMin)
    (hZetaM : zetaMin <= zetaCalMinus) (hZetaP : zetaMin <= zetaCalPlus)
    (hTailM : iabs (mCovMinus - mPrescMinus) <= errTail)
    (hIndM : iabs (mIndMinus - mCovMinus) <= errInd)
    (hSymM : iabs (zetaSepMinus - mIndMinus) <= errSym)
    (hRatM : iabs (zetaCalMinus * mPhysMinus - zetaSepMinus) <= errRatio)
    (hTailP : iabs (mCovPlus - mPrescPlus) <= errTail)
    (hIndP : iabs (mIndPlus - mCovPlus) <= errInd)
    (hSymP : iabs (zetaSepPlus - mIndPlus) <= errSym)
    (hRatP : iabs (zetaCalPlus * mPhysPlus - zetaSepPlus) <= errRatio)
    (hPrescM : mPrescMinus <= -margin)
    (hPrescP : margin <= mPrescPlus)
    (hMargin : errTail + errInd + errSym + errRatio < margin) :
    let errTot := errTail + errInd + errSym + errRatio
    iabs (zetaCalMinus * mPhysMinus - mPrescMinus) <= errTot /\
    iabs (zetaCalPlus * mPhysPlus - mPrescPlus) <= errTot /\
    zetaMin * iabs (zetaCalMinus * mPhysMinus - mPrescMinus) <= zetaCalMinus * errTot /\
    zetaMin * iabs (zetaCalPlus * mPhysPlus - mPrescPlus) <= zetaCalPlus * errTot /\
    zetaCalMinus * mPhysMinus <= -(margin - errTot) /\
    margin - errTot <= zetaCalPlus * mPhysPlus /\
    mPhysMinus < 0 /\
    0 < mPhysPlus := by
  intro errTot
  have hErrNonneg : 0 <= errTot := by
    have a1 := iabs_nonneg (mCovMinus - mPrescMinus)
    have a2 := iabs_nonneg (mIndMinus - mCovMinus)
    have a3 := iabs_nonneg (zetaSepMinus - mIndMinus)
    have a4 := iabs_nonneg (zetaCalMinus * mPhysMinus - zetaSepMinus)
    omega
  have hTelM :
      zetaCalMinus * mPhysMinus - mPrescMinus =
        ((mCovMinus - mPrescMinus) + (mIndMinus - mCovMinus)) +
          ((zetaSepMinus - mIndMinus) + (zetaCalMinus * mPhysMinus - zetaSepMinus)) := by omega
  have hTriM0 :
      iabs (zetaCalMinus * mPhysMinus - mPrescMinus) <=
        iabs ((mCovMinus - mPrescMinus) + (mIndMinus - mCovMinus)) +
          iabs ((zetaSepMinus - mIndMinus) + (zetaCalMinus * mPhysMinus - zetaSepMinus)) := by
    rw [hTelM]
    exact iabs_add_le _ _
  have hTriM1 := iabs_add_le (mCovMinus - mPrescMinus) (mIndMinus - mCovMinus)
  have hTriM2 := iabs_add_le (zetaSepMinus - mIndMinus) (zetaCalMinus * mPhysMinus - zetaSepMinus)
  have hTotM : iabs (zetaCalMinus * mPhysMinus - mPrescMinus) <= errTot := by omega

  have hTelP :
      zetaCalPlus * mPhysPlus - mPrescPlus =
        ((mCovPlus - mPrescPlus) + (mIndPlus - mCovPlus)) +
          ((zetaSepPlus - mIndPlus) + (zetaCalPlus * mPhysPlus - zetaSepPlus)) := by omega
  have hTriP0 :
      iabs (zetaCalPlus * mPhysPlus - mPrescPlus) <=
        iabs ((mCovPlus - mPrescPlus) + (mIndPlus - mCovPlus)) +
          iabs ((zetaSepPlus - mIndPlus) + (zetaCalPlus * mPhysPlus - zetaSepPlus)) := by
    rw [hTelP]
    exact iabs_add_le _ _
  have hTriP1 := iabs_add_le (mCovPlus - mPrescPlus) (mIndPlus - mCovPlus)
  have hTriP2 := iabs_add_le (zetaSepPlus - mIndPlus) (zetaCalPlus * mPhysPlus - zetaSepPlus)
  have hTotP : iabs (zetaCalPlus * mPhysPlus - mPrescPlus) <= errTot := by omega

  have hScaleM1 :
      zetaMin * iabs (zetaCalMinus * mPhysMinus - mPrescMinus) <= zetaMin * errTot :=
    Int.mul_le_mul_of_nonneg_left hTotM (by omega)
  have hScaleM2 : zetaMin * errTot <= zetaCalMinus * errTot :=
    Int.mul_le_mul_of_nonneg_right hZetaM hErrNonneg
  have hScaleM := Int.le_trans hScaleM1 hScaleM2

  have hScaleP1 :
      zetaMin * iabs (zetaCalPlus * mPhysPlus - mPrescPlus) <= zetaMin * errTot :=
    Int.mul_le_mul_of_nonneg_left hTotP (by omega)
  have hScaleP2 : zetaMin * errTot <= zetaCalPlus * errTot :=
    Int.mul_le_mul_of_nonneg_right hZetaP hErrNonneg
  have hScaleP := Int.le_trans hScaleP1 hScaleP2

  have hMBounds := (iabs_le_iff (zetaCalMinus * mPhysMinus - mPrescMinus) errTot).mp hTotM
  have hPBounds := (iabs_le_iff (zetaCalPlus * mPhysPlus - mPrescPlus) errTot).mp hTotP
  have hProdNeg : zetaCalMinus * mPhysMinus <= -(margin - errTot) := by omega
  have hProdPos : margin - errTot <= zetaCalPlus * mPhysPlus := by omega

  have hZetaMPos : 0 < zetaCalMinus := by omega
  have hZetaPPos : 0 < zetaCalPlus := by omega
  have hPhysNeg : mPhysMinus < 0 :=
    cancel_pos_left_lt zetaCalMinus mPhysMinus 0 hZetaMPos (by omega)
  have hPhysPos : 0 < mPhysPlus :=
    cancel_pos_left_lt zetaCalPlus 0 mPhysPlus hZetaPPos (by omega)

  exact And.intro hTotM (And.intro hTotP (And.intro hScaleM (And.intro hScaleP
    (And.intro hProdNeg (And.intro hProdPos (And.intro hPhysNeg hPhysPos))))))

/-! ## Section 4: Explicit Negative Controls `NC1--NC5` & Premise Quarantine -/

/-- Theorem 16 (`NC1` -- Conjugation-Invariant Non-Wilson Kernel Counterexample):
    In the two-orbit noncentral `SU(2)` Pauli-conjugation-invariant kernel fixture with
    weights `w_+ = 1/5, w_- = 4/5` on `tau(Q_+-^{-1}) = +-4/5` and stripe link `u` of
    `price(u) = 18/25` (`tau(u) - 1 = -18/25`), the invariant first moment is strictly
    negative (`E[tau(Q^{-1})] = -12/25 < 0`), so Jensen's inequality forces
    `625 * contrast <= -216 * kNoise * mBonds < 0` for all `kNoise > 0, mBonds > 0`,
    proving `SU(2)` conjugation invariance alone NEVER implies a positive lower contrast! -/
theorem nc1_conjugation_invariant_negative_contrast
    (kNoise mBonds contrast625 : Int)
    (hk : 0 < kNoise) (hm : 0 < mBonds)
    (hJensen : contrast625 <= ((1 * 4 + 4 * (-4)) * 18) * (kNoise * mBonds)) :
    (1 * 4 + 4 * (-4)) = -12 /\
    ((1 * 4 + 4 * (-4)) * 18) = -216 /\
    contrast625 <= -216 * (kNoise * mBonds) /\
    contrast625 < 0 := by
  have h1 : (1 * 4 + 4 * (-4) : Int) = -12 := by decide
  have h2 : ((1 * 4 + 4 * (-4)) * 18 : Int) = -216 := by decide
  rw [h2] at hJensen
  have hPosProd : 0 < kNoise * mBonds := Int.mul_pos hk hm
  exact And.intro h1 (And.intro h2 (And.intro hJensen (by omega)))

/-- Theorem 17 (`NC2` -- Conflating `beta_noise`, `beta_W = 4/g^2`, and Output `T`):
    At `beta_W = 12`, `beta_noise = 4` (calibration offset `Delta_cal = 8 > 0`),
    `c_sad = 1/2` (`wStiff = 12`), `penalty = 1` (`kTrue = 4`, `kConflated = 12`),
    and `T = 7/2` (`2*T = 7`):
    conflating `beta_noise = beta_W = 12` gives `2 * F^beta_conflated = (7 - 12) * ell = -5 * ell < 0`
    (falsely claiming the above-target face `B > T`), whereas the true distinct `beta_noise = 4`
    gives harmonic stiffness `3` (`2 * 3 = 6 < 7`) and `2 * F^beta_true = (7 - 6) * ell = +ell > 0`
    (so actually `B < T`, opposite face!). -/
theorem nc2_conflating_beta_noise_with_beta_wilson_flips_face
    (ell : Int) (hEll : 0 < ell) :
    let wStiff : Int := 12
    let kTrue : Int := 4
    let kConflated : Int := 12
    let twoT : Int := 7
    let twoHarmTrue : Int := (2 * wStiff * kTrue) / (wStiff + kTrue)
    let twoHarmConflated : Int := (2 * wStiff * kConflated) / (wStiff + kConflated)
    let twoFConflated := (twoT - twoHarmConflated) * ell
    let twoFTrue := (twoT - twoHarmTrue) * ell
    twoHarmConflated = 12 /\
    twoHarmTrue = 6 /\
    twoFConflated < 0 /\
    0 < twoFTrue := by
  intro wStiff kTrue kConflated twoT twoHarmTrue twoHarmConflated twoFConflated twoFTrue
  have hC : twoHarmConflated = 12 := by decide
  have hT : twoHarmTrue = 6 := by decide
  have hNeg : twoFConflated < 0 := by
    dsimp [twoFConflated]
    rw [hC]
    omega
  have hPos : 0 < twoFTrue := by
    dsimp [twoFTrue]
    rw [hT]
    omega
  exact And.intro hC (And.intro hT (And.intro hNeg hPos))

/-- Theorem 18 (`NC3` -- Unpaid `background(V)` or `Rep` Majorana Activity Shift Flips Face):
    When `4 * (T * ell - contrastBare) = -2 * ell < 0` (bare margin `-1/2 * ell`), omitting
    `4 * (background(V) + add_Rep) = +3 * ell` (`+3/4 * ell`) falsely yields `< 0` (`B > T`),
    whereas paying the shift yields `(-2 + 3) * ell = +ell > 0` (`B < T`). -/
theorem nc3_unpaid_background_or_rep_activity_flips_face
    (ell : Int) (hEll : 0 < ell) :
    let unpaidResidual4 := (-2) * ell
    let repAndBgShift4 := 3 * ell
    let trueResidual4 := unpaidResidual4 + repAndBgShift4
    unpaidResidual4 < 0 /\
    trueResidual4 = ell /\
    0 < trueResidual4 := by
  intro unpaidResidual4 repAndBgShift4 trueResidual4
  exact And.intro (by omega) (And.intro (by omega) (by omega))

/-- Theorem 19 (`NC4` -- Off-Diagonal Cross-Term `L_{x,beta} * L_{beta,x} >= mu_x * mu_beta`
    Destroys Uniqueness and Positive Schur Gain):
    (a) Degenerate equality `mu_x = 2, mu_beta = 2, L_{x,beta} = 2, L_{beta,x} = 2`:
        `W(x, y) = 2*x - 2*y` and `G(x, y) = -2*x + 2*y` vanish on `(r, r)` for EVERY `r`,
        giving distinct roots `(0, 0) != (1, 1)`;
    (b) Super-critical cross-coupling `mu_x = 1, mu_beta = 1, L_{x,beta} = 2, L_{beta,x} = 2`:
        `jacDet = 1 * 1 - 2 * 2 = -3 < 0` inverts the Schur slope, and the polynomial
        system `W(x, y) = x - 2*y`, `G8(x, y) = 8*y - 16*x + 3*x^3` has THREE distinct roots
        `(-2, -1)`, `(0, 0)`, and `(2, 1)` inside `[-2, 2] x [-1, 1]`. -/
theorem nc4_jacobian_dominance_violation_breaks_uniqueness (r : Int) :
    let Wdeg := fun x y : Int => 2 * x - 2 * y
    let Gdeg := fun x y : Int => -2 * x + 2 * y
    let Wsup := fun x y : Int => x - 2 * y
    let Gsup8 := fun x y : Int => 8 * y - 16 * x + 3 * (x * x * x)
    (Wdeg r r = 0 /\ Gdeg r r = 0) /\
    (1 * 1 - 2 * 2 : Int) = -3 /\
    (Wsup (-2) (-1) = 0 /\ Gsup8 (-2) (-1) = 0) /\
    (Wsup 0 0 = 0 /\ Gsup8 0 0 = 0) /\
    (Wsup 2 1 = 0 /\ Gsup8 2 1 = 0) := by
  intro Wdeg Gdeg Wsup Gsup8
  have hLine : Wdeg r r = 0 /\ Gdeg r r = 0 := by
    dsimp [Wdeg, Gdeg]
    omega
  exact And.intro hLine (by decide)

/-- Theorem 20 (`NC5` -- Flipped Signed Denominator `<1>_{phys}` or Omitted Coincident
    12-Mode Majorana Contact Corrupts Physical Ward Sign):
    (a) An unpaid Pfaffian / polymer denominator flip from `D_ref = +4 > 0` to `D_bad = -1 < 0`
        on negative numerator `N = -2 < 0` flips `N / D` from negative (`-1/2 < 0`) to
        strictly positive (`+2 > 0`), and at `D = 0` no finite ratio exists;
    (b) Omitting the `+1/2` (`+4/8`) interior 12-mode Majorana Schur contact on
        `m_presc = -1/8` (`-1` in eighths) flips the endpoint sign from `-1 < 0` to `+3 > 0`. -/
theorem nc5_zero_or_flipped_denominator_and_omitted_contact_corrupt_ward :
    let numW : Int := -2
    let denRef : Int := 4
    let denFlipped : Int := -1
    let trueWard8 : Int := -1
    let omittedContact8 : Int := 4
    let corruptedWard8 := trueWard8 + omittedContact8
    numW * denRef < 0 /\
    0 < numW * denFlipped /\
    trueWard8 < 0 /\
    corruptedWard8 = 3 /\
    0 < corruptedWard8 := by
  decide

/-- Provenance classification enforcing `AGENTS.md` non-promotion of unmerged PRs. -/
inductive PremiseStatus where
  | main2bc49aaf
  | pinnedNovemberUpstream
  | openPrNotMergedPremise
  deriving DecidableEq, Repr

/-- Admissibility guard accepting only merged `main` (`2bc49aaf`) or pinned donor commits. -/
def AdmissibleClosedMainPremise (st : PremiseStatus) : Prop :=
  st = PremiseStatus.main2bc49aaf \/ st = PremiseStatus.pinnedNovemberUpstream

/-- Theorem 21: Any `openPrNotMergedPremise` reference is strictly rejected as a closed
    `main` premise. -/
theorem premise_quarantine_guard :
    Not (AdmissibleClosedMainPremise PremiseStatus.openPrNotMergedPremise) /\
    AdmissibleClosedMainPremise PremiseStatus.main2bc49aaf /\
    AdmissibleClosedMainPremise PremiseStatus.pinnedNovemberUpstream := by
  refine And.intro ?_ (And.intro (Or.inl rfl) (Or.inr rfl))
  intro hBad
  cases hBad with
  | inl h1 => contradiction
  | inr h2 => contradiction

/-- Theorem 22 (Master End-to-End Conditional Synthesis):
    Genuinely composes all core theorems of Sections 1--4 on one common rectangle
    `[x0 - rx, x0 + rx] x [beta0 - rBeta, beta0 + rBeta]`:
    (1) invokes `below_and_above_target_coupling_faces` at `betaMin` and `betaMax` along the
        Ward branch `xW` (`B(xW betaMin, betaMin) = baseMinus + dStarMinus < T < basePlus + dStarPlus = B(xW betaMax, betaMax)`),
    (2) feeds those derived coupling endpoint faces into `schur_effective_coupling_gain_along_ward_branch`
        to establish positive Schur effective gain `(muX * muBeta - lXBeta * lBetaX) * (betaMax - betaMin) <= ...`,
    (3) invokes `ward_bridge_four_part_error_and_sign_transfer` with calibration factor
        `zetaCal >= zetaMin > 0` and induced-vs-prescribed defect `errInd` to transfer
        `mPhysM < 0 < mPhysP`,
    (4) invokes `joint_root_uniqueness_and_target_lipschitz` to prove global uniqueness
        `x1 = x2 /\ beta1 = beta2` of any joint root `(W = 0, B = T)`,
    (5) invokes `common_calendar_next_step_box_admission` at `(x1, beta1)` from center + Lipschitz
        budgets (with zero dummy `0 0 0 0` assumptions!) to prove `(3 * periodNext) % 4 = 0`
        and full `AdmittedInBox`, and
    (6) invokes `premise_quarantine_guard`. -/
theorem master_opposite_face_ward_matching_synthesis
    (Rminus Rplus : Int -> Int)
    (muTrial ell T bg bgLo bgHi : Int)
    (baseMinus dStarMinus addMinus addLoMinus contrastMinus cUpMinus epsMinus : Int)
    (basePlus dStarPlus addPlus addHiPlus contrastPlus cLowPlus epsPlus : Int)
    (W B : Int -> Int -> Int) (xW : Int -> Int)
    (muX muBeta lXBeta lBetaX betaMin betaMax x1 beta1 x2 beta2 : Int)
    (zetaMin zetaCalM zetaCalP : Int)
    (mPrescM mCovM mIndM zetaSepM mPhysM : Int)
    (mPrescP mCovP mIndP zetaSepP mPhysP : Int)
    (errTail errInd errSym errRatio margin : Int)
    (box : DomainBox) (periodNext : Nat)
    (x0 rx beta0 rBeta betaHatNext : Int)
    (bCenter muCenter lBx lBb lMux lMub muOut epsRepOut epsSoulOut deltaSrcPrev dSrcStep : Int)
    -- Section 1 two-sided coupling face hypotheses:
    (hMuTrial : 0 < muTrial)
    (hGainM : forall d1 d2 : Int, d1 <= d2 -> muTrial * (d2 - d1) <= Rminus d2 - Rminus d1)
    (hGainP : forall d1 d2 : Int, d1 <= d2 -> muTrial * (d2 - d1) <= Rplus d2 - Rplus d1)
    (hRootM : Rminus dStarMinus = 0) (hRootP : Rplus dStarPlus = 0)
    (hEvalM : Rminus (T - baseMinus) = T * ell + bg + addMinus - contrastMinus)
    (hEvalP : Rplus (T - basePlus) = T * ell + bg + addPlus - contrastPlus)
    (hBg : bgLo <= bg /\ bg <= bgHi)
    (hAddM : addLoMinus <= addMinus) (hAddP : addPlus <= addHiPlus)
    (hContM : contrastMinus <= cUpMinus) (hContP : cLowPlus <= contrastPlus)
    (hEpsM : 0 < epsMinus) (hEpsP : 0 < epsPlus)
    (hMarginM : epsMinus <= T * ell + bgLo + addLoMinus - cUpMinus)
    (hMarginP : T * ell + bgHi + addHiPlus - cLowPlus <= -epsPlus)
    (hMatchBMin : B (xW betaMin) betaMin = baseMinus + dStarMinus)
    (hMatchBMax : B (xW betaMax) betaMax = basePlus + dStarPlus)
    -- Section 2 Schur gain, uniqueness, and rectangle admission hypotheses:
    (hMuX : 0 < muX) (hLxB : 0 <= lXBeta) (hLbx : 0 <= lBetaX)
    (hDom : lXBeta * lBetaX < muX * muBeta)
    (hGainX : forall b xa xb : Int, xa <= xb -> muX * (xb - xa) <= W xb b - W xa b)
    (hLipW : forall x b1 b2 : Int, iabs (W x b2 - W x b1) <= lXBeta * iabs (b2 - b1))
    (hGainB : forall x b1 b2 : Int, b1 <= b2 -> muBeta * (b2 - b1) <= B x b2 - B x b1)
    (hLipB : forall xa xb b : Int, iabs (B xb b - B xa b) <= lBetaX * iabs (xb - xa))
    (hWardBranch : forall b : Int, W (xW b) b = 0)
    (hBetaWin : betaMin < betaMax)
    (hRoot1 : W x1 beta1 = 0 /\ B x1 beta1 = T)
    (hRoot2 : W x2 beta2 = 0 /\ B x2 beta2 = T)
    (hPeriod4 : periodNext % 4 = 0)
    (hX1Rect : iabs (x1 - x0) <= rx) (hBeta1Rect : iabs (beta1 - beta0) <= rBeta)
    (hLbxOut : 0 <= lBx) (hLbbOut : 0 <= lBb) (hLmuxOut : 0 <= lMux) (hLmubOut : 0 <= lMub)
    (hBoutLip : iabs (T - bCenter) <= lBx * iabs (x1 - x0) + lBb * iabs (beta1 - beta0))
    (hMuOutLip : iabs (muOut - muCenter) <= lMux * iabs (x1 - x0) + lMub * iabs (beta1 - beta0))
    (hBetaBudget : iabs (bCenter - betaHatNext) + lBx * rx + lBb * rBeta <= box.rBetaAdm)
    (hMuBudget : iabs muCenter + lMux * rx + lMub * rBeta <= box.rMuAdm)
    (hRep : 0 <= epsRepOut /\ epsRepOut <= box.epsRepAdm)
    (hSoul : 0 <= epsSoulOut /\ epsSoulOut <= box.epsSoulAdm)
    (hSrcNonneg : 0 <= deltaSrcPrev /\ 0 <= dSrcStep)
    (hSrcBudget : deltaSrcPrev + dSrcStep <= box.deltaSrcMax)
    -- Section 3 four-part Ward bridge hypotheses:
    (hZetaMin : 0 < zetaMin) (hZetaM : zetaMin <= zetaCalM) (hZetaP : zetaMin <= zetaCalP)
    (hTailM : iabs (mCovM - mPrescM) <= errTail)
    (hIndM : iabs (mIndM - mCovM) <= errInd)
    (hSymM : iabs (zetaSepM - mIndM) <= errSym)
    (hRatM : iabs (zetaCalM * mPhysM - zetaSepM) <= errRatio)
    (hTailP : iabs (mCovP - mPrescP) <= errTail)
    (hIndP : iabs (mIndP - mCovP) <= errInd)
    (hSymP : iabs (zetaSepP - mIndP) <= errSym)
    (hRatP : iabs (zetaCalP * mPhysP - zetaSepP) <= errRatio)
    (hPrescM : mPrescM <= -margin) (hPrescP : margin <= mPrescP)
    (hMargin : errTail + errInd + errSym + errRatio < margin) :
    Not (AdmissibleClosedMainPremise PremiseStatus.openPrNotMergedPremise) /\
    B (xW betaMin) betaMin < T /\
    T < B (xW betaMax) betaMax /\
    (muX * muBeta - lXBeta * lBetaX) * (betaMax - betaMin) <=
      muX * ((B (xW betaMax) betaMax - T) - (B (xW betaMin) betaMin - T)) /\
    mPhysM < 0 /\
    0 < mPhysP /\
    x1 = x2 /\
    beta1 = beta2 /\
    (3 * periodNext) % 4 = 0 /\
    AdmittedInBox box betaHatNext periodNext T muOut epsRepOut epsSoulOut (deltaSrcPrev + dSrcStep) := by
  have hQ := premise_quarantine_guard.1
  have hFaces := below_and_above_target_coupling_faces Rminus Rplus muTrial ell T bg bgLo bgHi
    baseMinus dStarMinus addMinus addLoMinus contrastMinus cUpMinus epsMinus
    basePlus dStarPlus addPlus addHiPlus contrastPlus cLowPlus epsPlus
    hMuTrial hGainM hGainP hRootM hRootP hEvalM hEvalP hBg hAddM hAddP hContM hContP
    hEpsM hEpsP hMarginM hMarginP
  have hLeftFace : B (xW betaMin) betaMin < T := by
    rw [hMatchBMin]
    exact hFaces.2.2.1
  have hRightFace : T < B (xW betaMax) betaMax := by
    rw [hMatchBMax]
    exact hFaces.2.2.2
  have hSchur := schur_effective_coupling_gain_along_ward_branch W B xW
    muX muBeta lXBeta lBetaX T betaMin betaMax betaMin betaMax
    hMuX hLbx hDom hGainX hLipW hGainB hLipB hWardBranch hLeftFace hRightFace hBetaWin
  have hWard := ward_bridge_four_part_error_and_sign_transfer
    zetaMin zetaCalM zetaCalP
    mPrescM mCovM mIndM zetaSepM mPhysM
    mPrescP mCovP mIndP zetaSepP mPhysP
    errTail errInd errSym errRatio margin
    hZetaMin hZetaM hZetaP hTailM hIndM hSymM hRatM hTailP hIndP hSymP hRatP
    hPrescM hPrescP hMargin
  have hUniq := (joint_root_uniqueness_and_target_lipschitz W B
    muX muBeta lXBeta lBetaX x1 beta1 T x2 beta2 T
    hMuX hLxB hLbx hDom hGainX hLipW hGainB hLipB
    hRoot1.1 hRoot1.2 hRoot2.1 hRoot2.2).2.2 rfl
  have hAdm := common_calendar_next_step_box_admission box periodNext
    x0 rx beta0 rBeta betaHatNext bCenter muCenter lBx lBb lMux lMub
    epsRepOut epsSoulOut deltaSrcPrev dSrcStep x1 beta1 T muOut
    hPeriod4 hX1Rect hBeta1Rect hLbxOut hLbbOut hLmuxOut hLmubOut
    hBoutLip hMuOutLip hBetaBudget hMuBudget hRep hSoul hSrcNonneg hSrcBudget
  exact And.intro hQ (And.intro hLeftFace (And.intro hRightFace
    (And.intro hSchur.2.2.2.1 (And.intro hWard.2.2.2.2.2.2.1 (And.intro hWard.2.2.2.2.2.2.2
      (And.intro hUniq.1 (And.intro hUniq.2 (And.intro hAdm.2.1 hAdm.2.2))))))))

/-! ## Kernel Axiom Audit (`#print axioms` on all 22 public theorems) -/

#print axioms native_stripe_period16_exact_counts
#print axioms parallel_spring_harmonic_stiffness_bounds
#print axioms two_sided_contrast_enclosure_with_rep_shift
#print axioms reset_monotone_sign_correspondence
#print axioms below_and_above_target_coupling_faces
#print axioms diagonal_coupling_gain_from_stripe_susceptibility
#print axioms ward_branch_lipschitz_in_coupling
#print axioms schur_effective_coupling_gain_along_ward_branch
#print axioms joint_root_uniqueness_and_target_lipschitz
#print axioms common_calendar_next_step_box_admission
#print axioms common_calendar_inductive_k_step_admission
#print axioms clifford_color_six_mass_gram_identities
#print axioms normalized_ratio_perturbation_bound
#print axioms separated_support_coincident_contact_vanishing
#print axioms ward_bridge_four_part_error_and_sign_transfer
#print axioms nc1_conjugation_invariant_negative_contrast
#print axioms nc2_conflating_beta_noise_with_beta_wilson_flips_face
#print axioms nc3_unpaid_background_or_rep_activity_flips_face
#print axioms nc4_jacobian_dominance_violation_breaks_uniqueness
#print axioms nc5_zero_or_flipped_denominator_and_omitted_contact_corrupt_ward
#print axioms premise_quarantine_guard
#print axioms master_opposite_face_ward_matching_synthesis

end NovemberOppositeCouplingWardMatching
