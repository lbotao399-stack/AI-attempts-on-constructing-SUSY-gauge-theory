# Independent Mathematical and Scope Review: Cliff40 05 (`#139`)

- **Verdict:** **ACCEPT** (bounded research packet at its stated analytic and algebraic scope; zero official score change).
- **Accepted author commit:** `a0728641b7f47bc8b460ae0444df6ae7e84d7997` on branch `work/139-covariant-dirac-reference` (branched from `main` `1393f147044ca7e3357b55e805cbdd4beca172c6`, containing declared task baseline `8a3955f7e378c1e7779e4e9123f4a83a8ce63e84`).
- **Multi-round audit history:** Round 1 (`f1e34baf1a28dcb64d2321e027fd7b5268057c79`, `REVISE`) $\to$ Round 2 (`0d1bc200a1fb38814aaf244372df3e9363743918`, `REVISE`) $\to$ Round 3 (`a0728641b7f47bc8b460ae0444df6ae7e84d7997`, `ACCEPT`).
- **Task / Issue / Route / Gate:** `cliff40-05`, [Issue #139](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/139) (parent `#118`, umbrella `#134`), route `wilson_majorana`, frozen gate `C16` (feeding `C15` via `cliff40-03`).
- **Human operator:** Li Botao (`lbotao399-stack`).
- **Author reviewed:** Google Antigravity (`Gemini`, main research agent).
- **Reviewer:** Google Antigravity, Gemini independent mathematical review subagent (a distinct internal AI review instance in the same model family; this is an internal AI mathematical and scope audit, **not** external human peer refereeing and **not** formal Lean-kernel verification).

---

## 1. Reviewed Immutable Bytes, Provenance, and File-Scope Audit

`git diff --name-only 1393f147044ca7e3357b55e805cbdd4beca172c6...a0728641b7f47bc8b460ae0444df6ae7e84d7997` confirms that the branch touches **only** files inside the declared task scope `n1/research/cliff40_20261126/05/`:

| File | Git blob SHA-1 | SHA-256 |
|---|---|---|
| `n1/research/cliff40_20261126/05/covariant_dirac_reference.md` | `c045b3de441d0ef35dae4a8c07339cdd7f517cb5` | `e58fb573d50c0d195cbe10f2a1e4bfdd9b50d352814ac9fbd8ea8ca797596440` |
| `n1/research/cliff40_20261126/05/verify_covariant_reference.py` | `c74b5fd1eb176b4842c6e7eddcf22dc63f28b204` | `ba7a9669b0cedd663bacfda3fe0be638204b2dacb20009ae6bcad8876b492b83` |
| `n1/research/cliff40_20261126/05/exact_certificate.json` | `6adf72f731777063100eef15d8811eee3a8444f3` | `10da3c7b899e7885df6a148e571622be2a36e78b912642c74fdfd7ad94277070` |
| `n1/research/cliff40_20261126/05/source_registry.json` | `0eb9e4068dee486b5bf7b1ec7fc093587b80a913` | `4b4d6c1570382e49bdbb8186976d0cb54aa7e15c1f1337ce6f6a5c77d59ba5d0` |
| `n1/research/cliff40_20261126/05/README.md` | `4068900f8165882c30bef88d42e8d5d6c1489a76` | `1a3daaf3d08a4cfbbed91bbbcc243debef3d5b79161c5b9cb45fb462ae196a33` |
| `n1/research/cliff40_20261126/05/CONTINUE.md` | `038f0e3d130b85b216c2752d40d0f2f23996da02` | `ed6a8ea7a5b50ab17ede215d5736fdceccf5894e5454781e5caef4d8c612887f` |

Every pinned source commit and `git_blob` in `source_registry.json` was independently verified via `git rev-parse <commit>:<path>`:

- `ROUTE` (`cfdabc5d342474f46eaf425c24367afaa7c2d2e3:n1/research/october_recovery_20261125/ROUTE.md`) $\to$ `afa5de471f474bf3beb66b2f3694ff5f44965bc6`.
- `Catalog` (`b1ad828db63243a62941cc7416fe970710ffc654:n1/milestones/catalog.md`) $\to$ `d2a6927ba4f102cfe3b3c1ca5ecd786b27b08886`.
- `N15` (`17afe8b9a789252b287ff4faab11af546ad16052:n1/research/october_recovery_20261125/15_majorana_block.md`) $\to$ `e1a695158d0d8dc34b9537e7fa439afc77c68f79`.
- `W1` (`f01793f6d1f7635210d5a1b0de8629b5596e675c:n1/research/october_route_20261125/w1_body_soul/README.md`) $\to$ `f39236ae0ceb8008c12fcfa7235fa62fb7f955bc`.
- `W4-README` (`6214ef4bd12e1bfae8d15e0c5611489f4ca7ee4f:n1/research/october_route_20261125/w4_fermion_rg_map/README.md`) $\to$ `14666fefff7d4610a3f7e19709aaf768a478c663`.
- `W4` (`6214ef4bd12e1bfae8d15e0c5611489f4ca7ee4f:n1/research/october_route_20261125/w4_fermion_rg_map/free/free_invariant_family.md`) $\to$ `90f291c7c02118caeefe61dd9f6e2abd41f908fa`.
- `Bridge` (`8014eea95b68db9e201be6f1b2e8929e86e68a15:n1/research/october_route_20261125/w5_soul_step/review/free_reference_bridge.md`) $\to$ `96e4f88f2e2c52479e133e58e20f41558b168fe1`.
- `W2` (`72cd7b4a952082f23555239bfa7ea9eef3b4bca4:n1/research/october_route_20261125/w2_fermion_block/CONTINUE.md`) $\to$ `51cd48092ea766cddad28858a88f7f72e42d0ca7`.
- `C03` (`99659dfc3f2bd752fd64dc763bc05c4aa2155a59:n1/research/cliff40_20261126/03/admitted_curved_history.md`, on `origin/work/134-cliff40-analytic-advance`, independently reviewed at its operator-inequality scope in `03/review_by_forced142.md`) $\to$ `75ed57ac564ec4296b8d05c090e3c1bb965c16db`.

`git merge-base --is-ancestor 8a3955f7e378c1e7779e4e9123f4a83a8ce63e84 1393f147044ca7e3357b55e805cbdd4beca172c6` and `git merge-base --is-ancestor 1393f147044ca7e3357b55e805cbdd4beca172c6 a0728641b7f47bc8b460ae0444df6ae7e84d7997` both hold.

---

## 2. Multi-Round Adversarial Audit Trail and Verified Resolutions

In accordance with `AGENTS.md` ("preserve failed approaches"), all defects caught during Rounds 1 and 2 and their verified resolutions in `a0728641b7f47bc8b460ae0444df6ae7e84d7997` are recorded explicitly:

1. **Round 1 (`f1e34baf1a28dcb64d2321e027fd7b5268057c79`) $\to$ `Verdict: REVISE`:**
   - **`M1` (Single-step $\mathcal{S}_L$ vs $j$-substep $\mathcal{S}_3^{\circ j}$ contact mismatch for $j \ge 2$):** The initial draft applied the single-step unit-precision Schur map $\mathcal{S}_L$ (flat contact $1/L$) at $L = 3^j$ ($j \ge 2$) as if its contact were the $j$-substep geometric sum $(1 - 3^{-j})/2$ of `[W4] Eq. (3)`. Counterexamples at $D^{\mathrm{flat}} = D_{0,1}$ ($R^{\mathrm{flat}} = 0$) showed $\mathcal{S}_9(D_{0,1};\mathbf{1})(\pi,0,0,0) = 6\mathbf{1}_4 \ne 2\mathbf{1}_4$ and, on the $2^4$ antiperiodic thermal mode $p = (\pi/2,0,0,0)$, $\mathcal{S}_9(D_{0,1};\mathbf{1}) = \frac{3}{5}\mathbf{1}_4 + \frac{9}{5}\mathrm{i}\gamma_0 \ne \mathbf{1}_4 + \mathrm{i}\gamma_0$. **Resolution verified:** Section 1 separates single-substep $\mathcal{S}_{L_{\mathrm{sub}}}$ (`Eq. (1a)`) from sequential ratio-$3$ composition $\mathcal{S}_3^{(j)}$ / $\mathcal{S}_3^{\circ j}$ (`Eq. (1b)`), used consistently in Proposition 4.1, Theorem 4.1, and Theorem 5.1; `NC4` in `verify_covariant_reference.py` locks in the exact $p = (\pi/2,0,0,0)$ non-equivalence (`4` nonzero matrix entries).
   - **`M2` (Fourier sign reversal $p \mapsto -p$):** Defining $K_{\mu,z}(r)$ with $\mathrm{e}^{+\mathrm{i}p\cdot r}$ while lifting along forward shifts $\psi(X + r \bmod n)$ gave symbol $D_{\mu,z}(-p)$ on $\mathrm{e}^{+\mathrm{i}p\cdot X}$ modes and mapped $D_W(m;p)$ to $-\frac{1}{2}(\mathbf{1}_4 + \gamma_\mu)$ at $+e_\mu$. **Resolution verified:** Standardized to the forward-shift Fourier convention $K(r) = (2\pi)^{-4}\int_{[-\pi,\pi]^4}\mathrm{e}^{-\mathrm{i}p\cdot r}D(p)\,\mathrm{d}^4 p$ (`Eq. (8a)`), with contour $\operatorname{Im} p_\nu = -2^{-24}\operatorname{sgn}(r_\nu)$ and symbolic SymPy integration check `check_fourier_sign_convention` (`9` checks matching `[N15]` Section 1.3 verbatim).
   - **`M3` (Unextracted $\Delta_{\mathrm{in}}^{\mathrm{int}}(U_{\mathrm{flat}})$ mass/kinetic components, omitted strip parameters, and $M_F$ maximum in Theorem 5.1):** Feeding unextracted $\Delta_{\mathrm{in}}^{\mathrm{int}}(U_{\mathrm{flat}})$ into $\mathcal{C}_{\mathrm{free}}$ allowed relevant $\delta m\,\mathbf{1}$ shifts ($3^j$ growth) to violate the $3^{-j/2}$ bound. **Resolution verified:** `Eq. (33)` extracts $(\mu, z)$ from the combined flat input $D_{\mathrm{in}}(U_{\mathrm{flat}}^{(0)})$ ($R_{\mathrm{tot}}^{\mathrm{flat}}(0) = 0$, $\partial_{p_\nu} R_{\mathrm{tot}}^{\mathrm{flat}}(0) = 0$), bounds both histories via $\max$, and derives $(\alpha_{\mathrm{strip}}, M_{\mathrm{strip}})$ directly from $\mathbb{Z}^4$ Combes–Thomas decay.
   - **`M4` (Invalid `< 1/64` parenthetical in Theorem 4.1(3) Region B):** Replaced `[Bridge]`'s crude factor $2$ with the exact Neumann factor $(1 - \rho_W)^{-1} < 1000/999$ ($\rho_W < 1/1000$), giving covariance perturbation $16826275125299024/205118914807828125 < 1/11$ and $\|D_{k-j}(\zeta;p)\| \le 33/8 < 5$, verified in `check_theorem_2_1_and_4_1_3_margins`.
   - **`N1`–`N3`:** Added the $24\sqrt{3} < 48$ Frobenius-to-operator proof on $\mathbb{C}^{12}$ for `Eq. (3)`, registered `[W1]` and `[W4-README]` in `source_registry.json`, separated reference-centered `[C03] Eq. (20)` from Wilson-orbit-centered `[C03] Eq. (19)`, and added `multiset_inversion_distance` swap-diameter verification.
2. **Round 2 (`0d1bc200a1fb38814aaf244372df3e9363743918`) $\to$ `Verdict: REVISE`:**
   - **`R2-M1` (Finite-torus vs $\mathbb{Z}^4$ quantifier and periodization-norm direction in rewritten Theorem 5.1):** `Eq. (34)` and $M_{F,s}$ were stated on the finite torus $\mathcal{H}_{3^{j-s}n}$ and then applied on $\ell^2(\mathbb{Z}^4)$ to derive $M_{\mathrm{strip}}$. Counterexample: at $z = 2, \mu = 0, R_{\mathrm{tot}}^{\mathrm{flat}} = 0$ on $\Lambda_{(6,6,6,6)}$ (resp. $\Lambda_{(3,3,3,3)}$), the finite-torus minimum of $\operatorname{Re}(D_{0,2} + Q_3^{\mathsf T} Q_3)$ is $\approx 1.0909 > 1$ (resp. $8/7 > 1$), whereas on $\ell^2(\mathbb{Z}^4)$ at $q = 0$ it equals $1$; likewise torus periodization obeys $\|A^{(N)}\|_{\mathrm{op},\alpha} \le \|K_A\|_{\mathrm{op},\alpha,\mathbb{Z}^4}$, not the reverse. **Resolution verified in `a0728641`:** Lemma 5.1 (via bounded truncated weights $\mathrm{e}^{\beta\min(\operatorname{dist}_1(x,y),R)}$, $R \to \infty$) and Lemma 5.2 cover $\mathcal{H}_N$ and $\ell^2(\mathbb{Z}^4)$ simultaneously; `Eq. (34)` imposes the $\gamma_{\mathrm{in}}/2$ real-part margin on $\mathcal{H}_{3^{j-s}n}$ (for $\mathbf{U}$) and on $\ell^2(\mathbb{Z}^4)$ (which automatically implies the finite-torus margin on every compatible flat holonomy $\mathbf{U}_{\mathrm{flat}}$); and $M_{F,0}, M_{F,s}$ use $\|K_{R_{\mathrm{tot}}^{\mathrm{flat}}}\|_{\mathrm{op},\alpha_0,\mathbb{Z}^4}$ and the volume-independent recursion $3 + \frac{12}{\gamma_{\mathrm{in}}}\mathrm{e}^{8\sigma_{s-1}}S(\sigma_{s-1}) + \mathrm{e}^{8\alpha_s}$, invoking periodization solely in the valid direction $\|A^{(N)}\|_{\mathrm{op},\alpha} \le \|K_A\|_{\mathrm{op},\alpha,\mathbb{Z}^4}$.
   - **`R2-M2` & `R2-N1`:** Corrected the sign order on line 211 to $A_{\mu,z;\nu;r} = -A_{\mu,z;\nu;-r} = +(2\pi)^{-4}\int_{[-\pi,\pi]^4}\sin(p\cdot r)V_{\mu,z;\nu}(p)\,\mathrm{d}^4 p$, and added the unconditional Sylvester determinant / $p = 0$ block-diagonalization proof on line 282 showing invertibility of all intermediate $3^4$-alias fluctuation matrices at every $p \in [-\pi,\pi]^4$.

---

## 3. Verification Summary of Accepted Mathematical Statements (`a0728641`)

1. **Section 1 & Section 2 (Kinetic resolvent, Parseval strip identities, and Theorem 2.1):**
   - `Eq. (3)` holds on general non-color-diagonal $12\times 12$ curved blocks via $\sum_{u,v=1}^{12}|(C_c A)(X,Y)_{uv}| \le 12\|(C_c A)(X,Y)\|_{\mathrm{F}} \le 24\sqrt{3}\|A(X,Y)\| < 48\|A(X,Y)\|$.
   - `Eq. (5)` holds holomorphically across the entire strip $\{|\mu|\le 2^{-16}\}\times[1/2,2]\times\mathcal{T}_{2^{-24}}$ via $[\mathbf{1}_4 + \frac{z-1}{2}D_{\mu,1}(p)]^{-1} = \mathbf{1}_4 - \frac{z-1}{2z}D_{\mu,z}(p)$.
   - Lemma 2.1 (`Eq. (6)`) and Theorem 2.1 (`Eqs. (7)–(11)`) hold unconditionally: Region A bracket perturbation $630821/2293760 < 1/3$ and norm cap $24579/65536 < 1$; Region B covariance perturbation $541196159/4026530880 < 1/6$ and norm cap $\le 3$; forward-shift Fourier bounds $\|K_{\mu,z}(r)\| \le 3\mathrm{e}^{-2^{-24}|r|_1}$ and $\|\partial_\mu K_{\mu,z}(r)\| \le 3\cdot 2^{17}\mathrm{e}^{-2^{-24}|r|_1}$ (`|\mu| \le 2^{-17}`).
2. **Section 3 (Covariant reference $D_{\mu,z}(V)$ and Theorem 3.1):**
   - Symmetric all-shortest-path parallel transport $W_V(X; r)$ (`Eqs. (12)–(14)`) reproduces `[W4]`/`[Bridge]` on $\mathrm{e}^{+\mathrm{i}p\cdot X}$ thermal modes at $V = \mathbf{1}$ and `[N15]`'s $D_W(m; V)$ on $K_{D_W(m)}$, satisfies exact $\mathrm{SU}(2)$ gauge covariance (`Eq. (15)`), thermal seam-shift equivalence, 96-element ($\varpi(0)=0$) hypercubic equivariance (`[N15] (Q1.d)`), **exact Majorana skew-symmetry** $(C_c D_{\mu,z}(V))^{\mathsf T} = -C_c D_{\mu,z}(V)$, and **quaternionic reality** $(\mathbf{1}\otimes B)D_{\mu,z}(V)(\mathbf{1}\otimes B)^{-1} = \overline{D_{\mu,z}(V)}$ (`Eq. (16)`), together with `Eqs. (17)–(19)` (multiset bubble-sort swap diameter $\sum_{\mu<\nu}|r_\mu||r_\nu| \le \frac{3}{8}|r|_1^2$ and identical seam signs on parallel temporal plaquette edges).
3. **Section 4 (Proposition 4.1 & Theorem 4.1):**
   - Zero-momentum extraction `Eq. (20)` is a global bijection between $(-2,2)\times(0,\infty)$ and $\{(\mu,z)\in\mathbb{R}\times(0,\infty) : 1 + z\mu/2 > 0\}$, evolving under $\mathcal{S}_3^{\circ j}(\,\cdot\,;\mathbf{1})$ by `Eq. (21)`.
   - All constants and intermediate fluctuation inverses in `Eqs. (23)–(25)` hold across both signs of real $\mu$ ($\pi + 2 < 6$, $54$, $3888/5 < 778$, geometric-mean interpolation, Region A/B massive Wilson strip cap $33/8 < 5$, and $(5 + 3)\cdot 2^{18} = 2^{21}$), retaining the full Wilson axial defect of `[W4] Eq. (28)`.
4. **Section 5 (Lemmas 5.1–5.2 & Theorem 5.1):**
   - Bounded truncated Combes–Thomas conjugation (`Eqs. (28)–(29)`), coarse-to-fine row/column norm transfer (`Eqs. (30)–(32)`), sequential curved ratio-$3$ recursion (`Eqs. (35a)–(35b)`), $(\ell^\infty,\ell^1)$ Hölder strip bound on $\max_\nu|\operatorname{Im} p_\nu| \le \alpha_j$, reference-centered `[C03] Eq. (20)` (`Eq. (36)`), and Wilson-orbit-centered `[C03] Eq. (19)` (`512|3^j\mu| + 4|z-1| + 25\cdot 3^{-j}`) all hold unconditionally and uniformly in torus periods.

---

## 4. Independent Executable Verification Receipt

Executed read-only from the repository root on `a0728641b7f47bc8b460ae0444df6ae7e84d7997`:

```sh
python3 -I -B n1/research/cliff40_20261126/05/verify_covariant_reference.py --check
```

- **Result:** Exit code `0`, output `{"status": "PASS", "fourier_checks": 9, "matrix_entries_verified": 147456, "nc1_violations": 8064, "nc2_violations": 4032, "nc3_curved_gw_nonzero": 1152, "nc4_single_step_S9_nonzero": 4}`, matching `exact_certificate.json` byte-for-byte.
- **Exactness & negative controls:** Zero floating-point operations (`Fraction`, `sympy.Rational`, `DomainMatrix` over `QQ_I`). Finite checks verify symbolic Fourier extraction (`9` checks), `147,456` matrix entries across four $192\times 192$ curved $2^4$ $\mathrm{SU}(2)$ torus identities, `6,561` shortest-path bounds plus `81` exact swap diameters, rational margins for Theorems 2.1, 4.1, and 5.1, and four genuine negative controls (`NC1`–`NC4`). Finite execution verifies finite matrix identities and rational constants; volume- and depth-uniform statements rest on the analytic proofs in `covariant_dirac_reference.md`.

---

## 5. Scope Boundaries and Excluded Conclusions

- **Included:** Gauge-covariant local reference class $D_{\mu,z}(V)$ preserving exact thermal seam, Majorana skew-symmetry, and quaternionic reality; exact zero-momentum extraction and signed-mass weighted contraction of the complete irrelevant bilinear (retaining full Wilson and curved GW axial defects); sequential ratio-$3$ curved Combes–Thomas forcing and quantitative next-step `cliff40-03` admission inequalities in the actual weighted norm.
- **Excluded (not claimed or inferred):** No integration over the conditional compact gauge measure $\nu_V(\mathrm{d}U)$ or large-field complement (`#142`, `#144`, `#146`), no `Regular`/`BudgetPoint` link-derivative jet closure (`#138`, `#140`), no identification of $\mu = 0$ with the nonperturbative Ward soft-gluino-mass root (`#150` / `B08`), no Lean 4 declarations or build (`new_lean_declarations = []`, `lean_build_run = false`), and no change to frozen milestone criteria or canonical route scores (`score_change_requested = false`; official totals remain `25 / 26 / 40`).

---

*Signed:* **Google Antigravity, Gemini independent mathematical review subagent** (28 November 2026; internal AI mathematical and scope review, not external human refereeing or formal Lean verification).
