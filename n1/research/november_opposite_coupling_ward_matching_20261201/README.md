# Opposite Coupling Face, Two-Parameter Shooting, Common-Calendar Admission, and Prescribed-to-Physical Ward Matching (`november_opposite_coupling_ward_matching_20261201`)

## Packet Overview & Governance

- **Packet Directory**: `n1/research/november_opposite_coupling_ward_matching_20261201/`
- **Coordinating Issue**: Issue `#150` (`[MAIN-CLIFF40-16-README]` `L65-101`, `B08` actual body, mass, and Ward-response suppliers), serving `[MAIN-NOVEMBER-PRIORITY]` Workstreams 1, 2, and 3
- **Primary Milestone Gates**: `B08`, `C15`, `C16` (interfacing downstream `C14`, `C17`, `C18` in `[MAIN-MILESTONE-CATALOG]`)
- **Active Route**: `wilson_majorana` (untwisted 4D $SU(2)$ adjoint Majorana Wilson fermion + canonical Wilson plaquette action $\beta_W = 4/g^2$, ratio-$3$ centered blocking, $4 \mid c$, antiperiodic temporal / periodic spatial fermion BCs)
- **Human Operator**: `Li Botao`
- **AI System**: `Google Antigravity (Gemini)`
- **Branch**: `work/150-november-opposite-coupling-ward-matching`
- **Base Commit SHA**: `2bc49aaff6fcbe8e9540c05a3938772989327073` (`origin/main`)
- **Strict Scope Honesty & Non-Claim Policy (`[MAIN-AGENTS-POLICY]`, `[MAIN-MILESTONE-LEDGER]`)**:
  - `score_change_requested = false` (`25/40`, `26/40`, `40/40` unchanged).
  - `issue_150_b08_c16_claimed_closed = false` (`Issue #150`, `B08`, `C15`, and `C16` remain open until full multi-step compact-integral integration on `main`).
  - `d_e_f_or_continuum_claimed = false` (no claim on `D01`--`D12`, `E01`--`E16`, `F01`--`F10`, or 4D continuum existence).
  - `open_pr_premises_promoted_to_main = false`: unmerged PR references are strictly rejected from `AdmissibleClosedMainPremise` (`Theorem 21` in `OppositeCouplingWardMatching.lean`).
  - `n1/research/november_majorana_transfer_20261201/` and all score/status/regulator files are untouched. Independent adversarial scope review (`scope_review.md`) is pre-allowed in `OPTIONAL_REVIEW_FILES`.

---

## Deliverables Manifest (5 Files, 100% 7-Bit ASCII)

| File | Role & Exact Verification Summary |
| :--- | :--- |
| `README.md` | Packet overview, theorem summary, scope-honesty boundaries, and portable reproduction commands. |
| `opposite_coupling_face_and_ward_matching.md` | Complete mathematical proofs of **Theorems 1, 2, and 3**, negative controls `NC1`--`NC5`, scope separation, and `1`-to-`1` cross-reference of all `45` entries in `source_registry.json`. |
| `OppositeCouplingWardMatching.lean` | Self-contained `Lean 4.19.0` (`--trust=0`, zero Mathlib, `0` warnings, `0` `sorry`, `0` custom axioms) formalization proving **`22` public theorems** with `#print axioms` on every public theorem (`propext`, `Classical.choice`, `Quot.sound` only). |
| `verify_opposite_coupling_ward_matching.py` | `100%` exact `int` + `fractions.Fraction` (`0` floats, zero SymPy/NumPy, AST zero-float & packet-wide 7-bit ASCII self-audit) verification suite passing **`55` assertions** standalone (`56` with explicit `--source-cache`, `0` failures) across `7` suites, including exact $SU(2)$ Pauli-orbit matrices, period-16 (`262,144`-bond, `393,216`-plaquette) stripe census, `96 x 6` (`24 I_6`) and `864 x 6` (`72 I_6`) Clifford-color Gram matrices, and negative controls `NC1`--`NC5`. |
| `source_registry.json` | Machine-verified `45`-entry source registry (`29` `main` @ `2bc49aaf` and `16` `pinned_november_upstream`: `8` `main`-manifest-backed across `[MAIN-CLIFF40-16-NATIVE-REGISTRY]` and `[MAIN-NOV-CHIRAL-MANIFEST]` + `8` external-cache-backed), cited `1`-to-`1` in `opposite_coupling_face_and_ward_matching.md`. |

---

## Summary of Addressed Supplier Obligations (`16/README.md` Lines 67--74 & 98--101)

1. **Opposite Coupling Face (`B(x, T + b_+) > T`), Positive Lower Contrast, & Diagonal Gain (`Sec. 1`, `Theorems 1--6`)**:
   - Separates generic $SU(2)$ conjugation-invariant laws (`NC1`, `[MAIN-CLIFF40-16-NATIVE-CONTINUE]` `L69-75`) from attractive Wilson stripe positivity via the exact conditional cumulant identity `(1.2)` and the 4D ratio-$3$ scale-invariant parallel-spring harmonic stiffness `(2 c_{\mathrm{sad}}\beta_W k)/(2 c_{\mathrm{sad}}\beta_W + k)` (`(1.3)`), keeping $\beta_W = 4/g^2$, $\beta_{\mathrm{noise}}$, and output coupling $T$ distinct (`NC2`) and tracking both $\mathrm{Clip.direct}$ (upper contrast conversion) and $\mathrm{Clip.upper}$ (lower contrast conversion).
   - Pays two-sided `background(V)` and `add(V, x, T +- b_+-)` bounds (including Majorana `Rep` regular activity shifts, `NC3`) to prove both $F^\beta(x, T - b_-) > 0 \implies B < T$ and $F^\beta(x, T + b_+) < 0 \implies B > T$, plus exact `background(V)` cancellation and positive diagonal coupling gain $\mu_\beta = (\chi_{\mathrm{stripe}} - L_{\mathrm{act},\beta})/(1 + \eta_d) > 0$.
2. **Two-Parameter `(x, delta_beta)` Shooting & Common-Calendar Domain Admission (`Sec. 2`, `Theorems 7--11`)**:
   - Combines the four paid faces on $[x_-, x_+] \times [T - b_-, T + b_+]$ with off-diagonal Jacobian dominance $\Delta_{\mathrm{jac}} = \mu_x \mu_\beta - L_{x,\beta} L_{\beta,x} > 0$ (`NC4`) to prove strict Schur-complement monotonicity $\Delta_{\mathrm{jac}}/\mu_x > 0$ along $x_{\mathrm{Ward}}(\delta_\beta)$, existence and global uniqueness of $(x_*(T), \delta_{\beta,*}(T))$, target-Lipschitz stability `(2.3)`, one-step rectangle `DomainBox` admission, and the $s$-step contractive polymer invariant $0 \le \varepsilon_s \le \varepsilon_{\mathrm{cap}} \le b_{\min}/2$ with monotone prefix source-loss bounds across $N_s = c \cdot 3^s$ (`4 | N_s`).
3. **Prescribed Six-Mass Ward Jet to Normalized Physical Separated Supercurrent Ward Bridge (`Sec. 3`, `Theorems 12--15`)**:
   - Bridges `[MAIN-CLIFF40-16-WARD-TAIL]`'s local `96 x 6` (`24 I_6`) / `864 x 6` (`72 I_6`) six-mass readout $m_W^{\mathrm{presc}}$ on $\Lambda_c$ (`c \ge 9`) to the scale-calibrated fine-lattice separated physical soft-mass observable $\zeta_{\mathrm{cal}}(x, \delta_\beta)\,m_W^{\mathrm{phys}}$ (`\zeta_{\mathrm{cal}} \ge \zeta_{\min} > 0`, $m_W^{\mathrm{phys}} = H^* / (N D^*)$ on $\Lambda_f$, $N = L_{\mathrm{block}} c = 3c$, $a_N := 1/N$; `[MAIN-CLIFF40-13-COUPLED-WARD]`, `[MAIN-CLIFF40-14-WARD-PERIOD-48]`), paying (i) the exponential cover/thermal-lift tail $C_{\mathrm{tail}}\mathrm{e}^{-b c / 4}$, (ii) the induced-vs-prescribed $Q_\xi$ density comparison $\varepsilon_{\mathrm{ind}}$, (iii) the separated Symanzik $O(a_N^2)$ defect with modular collar disjointness $\min(t, N - t) \ge r_{\mathrm{sep}} > r_{\mathrm{kern}}$ on $(\mathbb{Z}/N\mathbb{Z})^4$ (while interior 12-mode Schur contacts remain retained, `NC5`), and (iv) the signed physical denominator $\langle 1\rangle_{\mathrm{phys}} \ge \theta_Z > 0$ `divisionBill` ratio bound, proving uniform endpoint sign-transfer across $[T - b_-, T + b_+]$.

---

## Standalone Verification Commands

1. **Lean `4.19.0` `--trust=0` kernel verification** (`0` `sorry`, `0` custom axioms, `0` warnings, `22` public theorems):
   ```sh
   ~/.elan/bin/lean -t 0 n1/research/november_opposite_coupling_ward_matching_20261201/OppositeCouplingWardMatching.lean
   ```
2. **Zero-float exact rational/integer Python audit** (from `/tmp` with isolated flags, `0` `.pyc` artifacts; optionally pass `--source-cache "$NOVEMBER_UPSTREAM_CACHE"` to also verify the `8` external-cache-only upstream files in addition to the `8` `main`-manifest-backed upstream blobs):
   ```sh
   REPO_ROOT="$(git rev-parse --show-toplevel)"
   (cd /tmp && python3 -I -B "$REPO_ROOT/n1/research/november_opposite_coupling_ward_matching_20261201/verify_opposite_coupling_ward_matching.py" --json)
   ```
