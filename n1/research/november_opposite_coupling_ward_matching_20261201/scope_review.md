# Independent Adversarial Scope, Mathematical, Lean, and Provenance Review (`scope_review.md`)

- **Packet Directory**: `n1/research/november_opposite_coupling_ward_matching_20261201/`
- **Packet ID**: `november_opposite_coupling_ward_matching_20261201`
- **Coordinating Issue & Gates**: Issue `#150` (`[MAIN-CLIFF40-16-README]`), `wilson_majorana` route, supplier interfaces for `B08`, `C15`, and `C16` (`[MAIN-MILESTONE-CATALOG]`, `[MAIN-NOVEMBER-PRIORITY]`)
- **Branch & Base Commit**: `work/150-november-opposite-coupling-ward-matching` based on `2bc49aaff6fcbe8e9540c05a3938772989327073` (`origin/main`)
- **Author Role**: Main research authoring agent (`Google Antigravity (Gemini)`, operator `Li Botao`)
- **Independent Reviewer Role**: Separate read-only adversarial `research` subagent (`Google Antigravity (Gemini)`, distinct reviewer context; internal AI review, not external human peer review)
- **Final Review Verdict**: `ACCEPT` (Round 2, following full resolution of all Round-1 blocking and secondary items `B1`--`B4` and `S1`--`S2`)

---

## 1. Frozen Packet Hashes and Byte Manifest (Round-2 Accepted State)

All five packet deliverables were verified to be strict 7-bit ASCII (`0` bytes `>= 128`, `0` control characters outside `\t`, `\n`, `\r`), free of hardcoded host-home paths, and isolated to `n1/research/november_opposite_coupling_ward_matching_20261201/`:

| File | Bytes | Git Blob SHA-1 | SHA-256 |
| :--- | ---: | :--- | :--- |
| `README.md` | `7555` | `10238ec31e4ba71322946e9f2ed1f851e21f031b` | `13dd84f348a37f27ccd603f8a03573c2adeabde2cda0206979e0c7c429c599ee` |
| `opposite_coupling_face_and_ward_matching.md` | `45307` | `6d913cc58231e1ecde92005b83f20e410c16cd88` | `7d42a03bd933f04e3236fabb0c73471747215588a0537a1b1153588b2c7fa9e4` |
| `OppositeCouplingWardMatching.lean` | `73085` | `724de8dcb83b7d85d60fd48b04897075abddce5a` | `d89cdfd2527f81a88f4c6408514d78bb03f1711bbacf68c20d37c875a3afaec0` |
| `verify_opposite_coupling_ward_matching.py` | `59704` | `8b9a01159746ba7f160a7587f3086dc047429429` | `2ca12a08b0e8784f1176cc6d981af86a0139f25ff8f5667ad278b965ca87fb6e` |
| `source_registry.json` | `28865` | `5ae9204c55a40f18ee008fbd25ffc623111b78cc` | `f714c6608d528dbbe425ef38f2b7101e0f4f9a4c01a27529edf69912517e6bd0` |

---

## 2. Adversarial Review History (`Round 1` -> `Round 2`)

### 2.1 Round-1 Defects Identified (`Verdict: REQUEST CHANGES`)

In Round 1, line-by-line first-principles auditing against `[MAIN-CLIFF40-16-README]`, `[MAIN-CLIFF40-16-NATIVE-BODY]`, `[MAIN-CLIFF40-16-NATIVE-CONTINUE]`, `[MAIN-CLIFF40-16-WARD-TAIL]`, `[MAIN-CLIFF40-16-WARD-CONTINUE]`, `[MAIN-CLIFF40-12-WARD-GRAM]`, `[MAIN-CLIFF40-13-COUPLED-WARD]`, `[MAIN-CLIFF40-14-WARD-PERIOD-48]`, and `[MAIN-W6-TWO-PARAM-RESET]` identified four blocking defects (`B1`--`B4`) and two secondary precision items (`S1`--`S2`):

1. **`B1` (Lean Theorem 22 Overclaim vs Proof)**: `master_opposite_face_ward_matching_synthesis` claimed in its docstring and prose to combine both paid coupling endpoint faces, Ward-branch Schur gain, and next-step `DomainBox` admission, whereas the Round-1 proof omitted `below_and_above_target_coupling_faces` and `schur_effective_coupling_gain_along_ward_branch` and assumed a dummy `(hAdmRoot : AdmittedInBox box T periodNext T 0 0 0 0)` only to project `periodNext % 4 = 0`.
2. **`B2` (Lean Theorem 11 Non-Inductive Polymer/Source Step)**: `common_calendar_inductive_k_step_admission` assumed `sumIntList dSrcSteps <= deltaSrcMax` verbatim without intermediate prefix bounds and proved only a one-step distributive rewrite `2 * (epsInit + stepIncr) <= epsCap` instead of an `s`-step contractive polymer recurrence.
3. **`B3` (Section 3 Coarse-to-Fine Calibration `zeta_cal`, Induced-vs-Prescribed `Q_xi` Defect `eps_ind`, `H^* / (N D^*)` Weak-Coupling Scaling, and Symbol Overloading)**:
   - Equating coarse-unit C13 mass `m_W^{presc}` on `Lambda_c` (`c = N / 3`) directly to fine-unit separated soft mass `m_W^{phys}` on `Lambda_f` omitted the positive scale/renormalization calibration factor `zeta_cal(x, delta_beta) >= zeta_min > 0` (`~ 3 z_chi Z_chi / Z_S`, while `Z_T > 0` cancels in `(3.1)`).
   - Theorem 3 omitted the induced-vs-prescribed `Q_xi` density comparison term `eps_ind` required by `[MAIN-CLIFF40-12-WARD-GRAM]` `Eq. (21)` and `[MAIN-CLIFF40-16-WARD-CONTINUE]`.
   - Unrescaled `c_1 tau_2 - c_2 tau_1 = (g^4 / N^9) D^*` vanishes as `g -> 0`; `[MAIN-CLIFF40-14-WARD-PERIOD-48]` `Eqs. (3), (5)` certify `D^* > 7506` with `m_W^{phys} = H^* / (N D^*)`, and Round-1 Suite 5 contained an algebraic no-op `((n_ref_m + eps_n) * one_phys**2) / one_phys**2` instead of genuine `divisionBill` (`[UPSTREAM-CHIRAL-BRIDGE]`) propagation.
   - Symbol `L` was overloaded across blocking ratio `3`, depth-`s` period, and coarse period `c >= 9`, and `a_N` was undefined.
4. **`B4` (Torus-Wraparound Separation on `(Z / N Z)^4` and Lean Theorem 14)**: On a periodic/antiperiodic temporal circle `Z / N Z`, `t >= r_sep > r_kern` alone fails at `t = N - 1` (`N - t = 1 <= r_kern`), which wraps across `x_0 = 0`; both `r_sep <= t` and `t + r_sep <= N` (`min(t, N - t) >= r_sep > r_kern`) are required, and Lean Theorem 14 needed genuine modular collar disjointness `(u0 % nPeriod) != (v0 % nPeriod)` rather than an `if t <= rKern` indicator.
5. **`S1` (Extended Trial Collar in Theorem 1)**: Needed explicit collar domain `I_{collar} = [-w_{trial} - Delta_b, w_{trial} + Delta_b]` ensuring `B_1 - b_2` and `B_2 - b_2` remain inside the `Reset.response` Lipschitz interval.
6. **`S2` (Suite 1 & Suite 6 Self-Audit Tightening)**: Needed host-home path checks on `OPTIONAL_REVIEW_FILES` (`scope_review.md`) and mechanical 22-row markdown `#print axioms` table synchronization against `OppositeCouplingWardMatching.lean`.

### 2.2 Round-2 Verification of Fixes (`Verdict: ACCEPT`)

Every item (`B1`--`B4`, `S1`--`S2`) was verified line-by-line in Round 2:

- **`B1` Verified**: `master_opposite_face_ward_matching_synthesis` (`OppositeCouplingWardMatching.lean:1283-1390`) genuinely invokes `below_and_above_target_coupling_faces`, feeds the resulting `B (xW betaMin) betaMin < T < B (xW betaMax) betaMax` brackets into `schur_effective_coupling_gain_along_ward_branch`, invokes `ward_bridge_four_part_error_and_sign_transfer`, invokes `joint_root_uniqueness_and_target_lipschitz`, invokes `common_calendar_next_step_box_admission` at `(x1, beta1)` from center + Lipschitz budgets (proving `(3 * periodNext) % 4 = 0` and full `AdmittedInBox` with zero dummy `0 0 0 0` hypotheses), and invokes `premise_quarantine_guard`.
- **`B2` Verified**: `common_calendar_inductive_k_step_admission` (`OppositeCouplingWardMatching.lean:798-877`) proves `sumIntList_take_bounds` (`0 <= sumIntList (dSrcSteps.take k) <= sumIntList dSrcSteps <= deltaSrcMax` for all `k : Nat`) and `contractive_polymer_seq_invariant` (`0 <= epsSeq s <= epsCap` and `2 * epsSeq s <= bMin` for all `s : Nat` under `den * epsSeq (j + 1) <= thetaNum * epsSeq j + den * etaStep` and `den * etaStep <= (den - thetaNum) * epsCap`) by structural induction, matched by `s = 0..6` checks in Suite 4 (`verify_opposite_coupling_ward_matching.py:792-827`).
- **`B3` Verified**: `opposite_coupling_face_and_ward_matching.md` (`L31, 36, 101, 117-141`), `OppositeCouplingWardMatching.lean` (`L1021-1123`), and `verify_opposite_coupling_ward_matching.py` (`L996-1115`) disambiguate `L_{block} = 3`, `c >= 9`, `N = 3 c`, `a_N := 1 / N`; incorporate `zeta_cal(x, delta_beta) >= zeta_min > 0`, `eps_ind`, `D^* = (N^9 / g^4)(c_1 tau_2 - c_2 tau_1) > 7506`, and `m_W^{phys} = H^* / (N D^*)`; kernel-check cleared-denominator `zetaMin * |zetaCal * mPhys - mPresc| <= zetaCal * errTot`; and test genuine `division_bill` propagation with `<1>_{phys} != 1` at `N = 48`.
- **`B4` Verified**: `separated_support_coincident_contact_vanishing` (`OppositeCouplingWardMatching.lean:979-1020`) proves `0 < u0 - v0 < nPeriod` and `Not (u0 % nPeriod = v0 % nPeriod)` from `rSink + rProbe <= rKern < rSep <= t` and `t + rSep <= nPeriod`, and Suite 5 (`verify_opposite_coupling_ward_matching.py:957-994`) verifies both disjointness at `t = 16, N = 48` and seam-wraparound failure at `t = 47, N = 48`.
- **`S1` & `S2` Verified**: `I_{collar}` is explicit in Theorem 1 (`opposite_coupling_face_and_ward_matching.md:62, 71, 77, 81`), Suite 1 checks `OPTIONAL_REVIEW_FILES` for zero host-home paths (`L292-302`), and Suite 6 (`L1162-1195`) enforces exact 22-row markdown `#print axioms` table parity.

---

## 3. Independent Tool Execution Receipts

1. **Lean `4.19.0` `--trust=0` Kernel Audit**:
   - Command: `lean -t 0 n1/research/november_opposite_coupling_ward_matching_20261201/OppositeCouplingWardMatching.lean`
   - Result: Exit code `0`, `0` warnings, `0` `sorry`/`admit`, `0` custom axioms, `22` public theorems verified (`native_stripe_period16_exact_counts`, `nc5_zero_or_flipped_denominator_and_omitted_contact_corrupt_ward`, and `premise_quarantine_guard` depend on no axioms; all remaining `19` theorems depend only on subsets of `[propext, Classical.choice, Quot.sound]`, matching `opposite_coupling_face_and_ward_matching.md:152-173` `22/22`).
2. **Exact Rational/Integer Python Verifier & Provenance Audit**:
   - Standalone command (from `/tmp` with `python3 -I -B`): `PASS` (`55` passed, `0` failed, `0` floating-point literals, `8/16` upstream entries verified via `main` manifests at `2bc49aaf`).
   - External-cache command (`--source-cache "$NOVEMBER_UPSTREAM_CACHE"`): `PASS` (`56` passed, `0` failed, `29/29` `main` blobs + `8/8` `main`-manifest upstream blobs + `8/8` external-cache-only upstream blobs verified byte-for-byte, `45/45` `1`-to-`1` citation parity).

---

## 4. Mandatory Scope Disclaimer (`[MAIN-AGENTS-POLICY]`, `[MAIN-MILESTONE-LEDGER]`)

- **No Milestone Closure or Score Change Claimed**: `score_change_requested = false` (`25/40`, `26/40`, `40/40` remain frozen); `issue_150_b08_c16_claimed_closed = false`; `d_e_f_or_continuum_claimed = false`.
- **Conditional vs Open Obligations**: Theorems 1, 2, and 3 in this packet are conditional supplier theorems and kernel-checked discrete/algebraic reductions. Unconditional compact fine-gauge verification of `(H-Stripe-Low)`, induced-vs-prescribed `Q_xi` density bounds `eps_ind`, multi-step cover-template closure beyond first-step suppliers, and end-to-end closure of `Issue #150`, `B08`, `C15`, and `C16` on `main` remain open. Unmerged PR references remain strictly quarantined (`premise_quarantine_guard`).
