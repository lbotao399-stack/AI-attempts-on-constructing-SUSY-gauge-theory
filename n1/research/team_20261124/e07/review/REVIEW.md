# Independent AI review (Claude Code subagent, reviewer distinct from the author) of the E07 inventory, working tree of 26 November 2026

Object: `../README.md` and `../verify_defect_inventory.py` at commit `3d9aae47d156e16f79a90f8c7928f7ef45e76d1d` (branch `work/16-e07-defect-inventory`, working tree clean apart from this directory). Sources read in full at `255e23b6e4dfc9ea0522f70b12f82e95eaeb534a`: `CW` = `current_and_ward.md`, `SLD` = `source_link_derivative.md`, `E01` = `thermal_channels.md`, `E05` = `local_high_energy_subtraction.md`, `E03` = `positive_mass_contact.md`. Also read: B08 packet (PR #75, branch `work/15-b08-wilson-condition`), PR #64 README (branch `work/62-wilson-one-loop-mass`), PR #163 `E07/e07-wilson-cubic-internal-wick.md`, October digest `06_observables_uv_limit.md` and `ROUTE.md` (branch `work/85-october-recovery`). The note and its script were not edited.

## 1. Verdicts per table row

| row | verdict | content |
|---|---|---|
| D1 $m\gamma(F)\lambda$ | CORRECTED | $k=-1$ (fixed lattice $m$), $k=0$ ($m=a\,m_{\rm phys}$): confirmed (R1, numerics). Corrections: (a) with $\chi_E,\chi_B$ in the E01 trace normalization of §0, $\sum_a\gamma(F^a)\lambda^a=-2(\chi_E+\chi_B)$ (R5), so D1 contributes $-2m/a$, not $m/a$; (b) "critical bare mass is negative" is a formal one-loop value from open PR #64 and a conditional statement of B08 W2, not a fact; E05 §8 only says nonnegativity is not shown; (c) B08 RC is one probe $\chi(0)$ with two functionals $\ell_1,\ell_2$, not a "two-probe functional" |
| D2 $\gamma(F)W\lambda$ | CONFIRMED (order); GAP (estimate column) | $\gamma(F_{\rm cell})W\lambda_{\rm cell}=-\tfrac12a^{11/2}\gamma(F)\nabla^2\lambda+O(a^{15/2})$ re-derived (R2) and checked to relative $O(a^2)$; estimate column names categories, not a source norm (O4) |
| D3 $B_{\rm cubic}$ | CONFIRMED (orders), CORRECTED (replay count) | coincident part $=-\tfrac{g^2}2(O_T+O_S)=0$; first remainder $a^{11/2}\tfrac{g^2}2\sum_\mu\epsilon_{abc}(\lambda^{bT}C\nabla_\mu\lambda^c)\gamma_\mu\lambda^a$, $k=1$ (R4), checked on a smooth $SU(2)$ background to relative $O(a)$. The $k=1$ term comes from the identity-spin (Wilson) part of $XD_W$; the $\gamma_\mu$ part cancels between the two links at $O(a)$. "304 nonzero monomials" is false: 84 (O11) |
| D4 $-R_{\rm product}$ | CONFIRMED | $k=2$; leading term $R_{\rm product}=\tfrac12a^{13/2}\sum_\mu[\gamma(\nabla_\mu F)\gamma_\mu\nabla_\mu^2\lambda+\gamma(\nabla_\mu^2F)\gamma_\mu\nabla_\mu\lambda]+O(a^{17/2})$ (R3), checked |
| D5 $-R_{\rm Bianchi}$ | CONFIRMED | $k=2$, $a^{-13/2}R_{\rm Bianchi}$ has a nonzero limit (38.9, 10.7 on two backgrounds) |
| D6 $-R_{\rm force}$ | CONFIRMED | $k=2$, nonzero limit (85.2, 19.8); independently $a^{-3}E_\nu\to\nabla^\mu F_{\mu\nu}$ with relative error $O(a^2)$ using the exact substitution rule of CW (6) |
| D7 contact | CORRECTED | CW (13) is the Berezin equation of the route (14), not a term of (21); in (21) the contact is $g\langle Q_\xi O\rangle$ with CW (15), (22). Existing exact control for the $\gamma(F)D_W\lambda$ contact is E03 (8)–(9) ($0\le m\le1/2592$), not cited. Vanishing condition must read: $\xi$ vanishes at every site carrying a $\lambda$-row of $O$ and at both endpoints of every link on which $O$ depends ($v_{x\mu}$ contains $\xi_x$ and $\xi_{x+\mu}$). Source-row link derivatives in $Q_\xi O$ and their rescaling are not shown (O5) |
| D8 thermal seam | CONFIRMED | CW §5, §7. "F gates" not checked (outside pinned sources) |
| D9 blocked representation | GAP | SLD (7) has six differentiated-minor groups; none is tabulated, rescaled or mapped to D1–D8; "no new term" holds only for the total (O3) |

## 2. Verdicts per section

| § | verdict | content |
|---|---|---|
| §0 identity | CONFIRMED | (21), (19) transcribed exactly |
| §0 normalization | CONFIRMED | $\lambda_{\rm cell}=a^{3/2}\lambda$, $\xi_{\rm cell}=a^{-1/2}\xi$ (CW §5); $F_{\rm cell}=a^2F+O(a^4)$; $E_{\rm cell}=a^3\nabla^\mu F_{\mu\nu}+O(a^5)$; $\partial^c=a\partial+O(a^3)$; $W=-\tfrac{a^2}2\nabla^2+O(a^4)$; $\sum\partial^cS_{\rm cell}=a^{9/2}\partial S+O(a^{13/2})$; contribution formula (R1). All four expansions checked numerically with fitted error exponent $2.00\pm0.01$. Minor omissions: coupling factors and CW (3) (O4, O13) |
| §0 mixing basis | CONFIRMED | E01 §2–§6 |
| §1 completeness | CONFIRMED for $B$ and (21); GAP for SLD (7) | every term of (19) ($R_{\rm product},R_{\rm Bianchi},R_{\rm force}$, mass, Wilson, both links of the cubic) and of (21) (current, contact, defect, seam) is present; SLD (7) and the source-row derivatives of $Q_\xi O$ are one row each without content |
| §2 | CONFIRMED as heuristic; label CORRECTED | content is formal power counting; label "DERIVED" contradicts §7 ("heuristic"); use HEURISTIC (O10) |
| §3 | CONFIRMED (choice), CORRECTED (normalization), GAP (definition) | choice consistent with E05 §8 (no normalized step at negative mass) and E01 §2 ($c_E\ne c_B$ allowed); $-2m/a$ (R5); $c_E,c_B$ have no finite-$N$ definition (O2) |
| §4 T1 | FALSE (stated consequence), GAP (definition, hypotheses) | counterexample in R6; repair in O1, O2, O9 |
| §4 T2 | GAP | omits the two E01 residual classes; imports the October construction without the full-domain statement (O6, O9) |
| §5 Part 1 | CONFIRMED | byte-identical replay (`replay/`, sha256 `5b55fb47…`) reproduces the committed JSON except runtime; max relative residual of CW (10) $4.06\times10^{-14}$; fitted powers as tabulated. What the identity test does not test: O12 |
| §5 Part 2 | CORRECTED | constant field: all coefficients 0 (confirmed); linear profile: 84 nonzero ordered monomials, max coefficient 1, all of $\eta$-degree 1 (the script's 304 counts dictionary entries including 220 exact cancellations) |
| §7 | CORRECTED | "complete for the finite identity" true for (19), (21), not for SLD (7); T1 must be restated |

## 3. Objections

**O1 (fatal for T1).** T1 claims: $a_N|c_E-c_B|\to0$ and $\tfrac{m_N}{a_N}+\tfrac12(c_E+c_B)=o(a_N^{-1})$ remove both channels. In physical units the residual coefficients are $\pm\tfrac12(c_E-c_B)+o(a^{-1})$, which need not tend to $0$; counterexample R6. B08 RC requires $N\mathfrak m_N\to0$, i.e. physical soft mass $\mathfrak m_N/a_N\to0$, one power of $a$ stronger. Repair:
$$\text{T1}':\ \lim_{N\to\infty}\big(c_E(N)-c_B(N)\big)=0\ \ (\text{physical units}),\qquad \frac{m_N}{a_N}+\tfrac12\big(c_E+c_B\big)\to0 .$$
The note's heuristic (finite-size suppression $e^{-\ell/s}$ at scale $s$) gives $\sum_{a\le s\le\ell}s^{-1}e^{-\ell/s}=O(\ell^{-1})$, i.e. $c_E-c_B=O(\ell^{-1})$: it supports the stated weak form, not T1$'$. T1$'$ needs $c_E,c_B$ defined so that scale-$\ell$ (thermal-state) contributions are excluded; this must be said.

**O2 (gap).** $c_E(N),c_B(N)$ are "total power-divergent projections", not finite-$N$ quantities. The cited B08 §2 construction does not define them: with $b_i^{(O)}=A\tau_i^{(O)}+\mu_Ee_i^{(O)}+\mu_B\beta_i^{(O)}$, $e_i^{(O)}=\ell_i\langle\chi^E_tO\rangle$, $\beta_i^{(O)}=\ell_i\langle\chi^B_tO\rangle$, $c_i=e_i+\beta_i$, B08 (2.3) gives
$$\hat\mu^{(O)}=w^{(O)}\mu_E+(1-w^{(O)})\mu_B,\qquad w^{(O)}=\frac{e_1\tau_2-e_2\tau_1}{c_1\tau_2-c_2\tau_1},$$
so probe-separated B08 functionals give $\hat\mu^{(E)}-\hat\mu^{(B)}=(w^{(E)}-w^{(B)})(\mu_E-\mu_B)$, which vanishes whenever $w^{(E)}=w^{(B)}$. Repair: define $(A,\mu_E,\mu_B)$ by the four equations $i=1,2$, $O\in\{\chi^E(0),\chi^B(0)\}$ (three unknowns; state the nonvanishing $3\times3$ minor replacing $\delta\ne0$), and $c_{E,B}=\mu_{E,B}/a$ in the colour-component normalization of B08.

**O3 (gap).** SLD (7):
$$XP_2=(Xw)[K_{12}M_0+M_2(r_1,r_2)]+w\Big[(XK_{12})M_0-\tfrac12K_{12}\textstyle\sum(XA)_{ij}M_2(e_i,e_j)+M_2(Xr_1,r_2)+M_2(r_1,Xr_2)-\tfrac12\sum(XA)_{ij}M_4(e_i,e_j,r_1,r_2)\Big],$$
with $XL=XD_W+(XQ^\dagger)Q+Q^\dagger XQ$, $Xw=\tfrac12w\,{\rm Tr}[G\,XL]$, $XK_{12}$, $Xr_s$, $XA$ of SLD (6). D9 states "no new term" without listing them. Repair: one row per group, with origin: $XD_W$-parts ↔ D3 (internal contractions of $B_{\rm cubic}$, including the one-internal-pair channel of PR #163); $XF_s$-parts ↔ source-row derivatives (D7) and the current row; $XQ$-parts cancel identically because $P_2$ equals the unblocked coefficient for every coisometry $Q$; plus the blocked source normalization ($Q\lambda/\sqrt3$, precision $3C$, $3^{-6V_c}$).

**O4 (gap).** No row states an exact source norm. Required form (example): for separated tests,
$$\Big|\sum_x\xi_x^TC\big\langle(D_i-\text{subtractions})(x)\,O\big\rangle_N\Big|\le\varepsilon_N\,\|\xi\|_{C^k}\,\|O\|,\qquad\varepsilon_N\to0,$$
with the test seminorm (E05 uses $\|f\|_\infty\sum_p|\hat h(p)||p|^6$) and the source norm of $O$ named. Coupling factors are not tracked: canonical current $S_\mu/g$ multiplies every defect row by $g_N^{-1}=(\log N/K)^{1/2}$ (E05 §5); the cubic carries $g^2$; the contact carries $g$.

**O5 (gap).** D7 rescaling and source derivatives: $g\,Q_\xi\lambda_{\rm cell}=-\gamma(F_{\rm cell})\xi_{\rm cell}=a^{3/2}(-\gamma(F)\xi)$; link part $v_{\rm cell}=a\,\delta_{\rm phys}A$ (CW §5) acting on every curvature, test row and averaging path of $O$; odd-source sign (22). Not shown. Citation corrections in the D1 and D7 rows above.

**O6 (gap).** T2 subtracts $\Pi_{7/2}B$ and the dimension-$9/2$ redefinitions, then claims the remainder of D2–D6 tends to $0$. E01 §5: after divergences, Bianchi and equations of motion two classes ($A_3$, $O_T$) remain and are not removable by redefinitions. Their total coefficients must vanish: a signed-cancellation statement, not insertion transport. Repair: T2a (coefficients of $A_3,O_T$ in the complete defect tend to $0$), T2b (normalized irrelevant remainder tends to $0$).

**O7 (minor).** R5: replace $\tfrac ma$ by $-\tfrac{2m}a$ in §3 and T1, or define $\chi^E,\chi^B$ with colour components as in B08.

**O8 (minor).** "critical bare mass is negative (one-loop $-0.65143g^2$, PR #64)": PR #64 is open; value $=-51.4347\,C_A/(16\pi^2)$, $C_A=2$ (arithmetic confirmed: $0.651428$); formal infinite-volume coefficient. Write "formal one-loop", and add the B08 §5 scope: critical mass inside $|m|\le1/2592$ needs $0.65143g^2<1/2592$, i.e. $g^2<5.92\times10^{-4}$ (formal).

**O9 (minor).** T1 inherited hypotheses incomplete: $g_N^2=K_0/\log N$, $t_N=N/3$, the nonvanishing minor of O2, $J_N\subset I$, B08 H6 (normalized bounds at negative mass, open). "October lattice family" is not the pinned model; the October digest's activities carry indicators $\mathbf 1[\text{admissible}(U,b)]$ and list absence of Grassmann variables and of a relevant mass parameter; any use in T1/T2 must state that the full compact Wilson domain is kept (acceptance clause 1). B08 tests are sharp timeslices, not "smooth tests".

**O10 (minor).** §2 label DERIVED → HEURISTIC.

**O11 (minor).** Part 2: 84 nonzero ordered monomials, not 304. The replay checks the total cubic only; it does not check E01 (6) separately nor the $\eta$-degree. Reviewer check: E01 (6) exactly ($\max|O_T|=4$, $O_S+O_T=O_E-O_T=O_B+O_T=0$), $\eta$-degree 1 only, equality with the closed form of R4.

**O12 (minor).** The CW (10) identity test is insensitive to $E$ (cancels, as the note says), to the clover normalization and to the choice of orthogonal transport (any $\mathrm{Ad}$ used consistently in $T_\mu F$, $T_\mu\lambda$ satisfies (10)); these normalizations are tested only through the fitted orders ($R_{\rm force}$ at $k=2$ ties $E$ to the clover). Independent coefficient checks: §5 below.

**O13 (minor).** Rows absent though exact: Haar/Berezin divergence $=0$ by CW (16); hopping-source factor $(2\kappa)^{-1/2}$ of CW (3); temporal seam signs inside $T_\mu$, $W$, $K$, $XD_W$ (the replay runs without a seam).

**O14 (minor).** The note never states that E03/E05 are subtractions/contact identifications and not conservation; §4 below supplies it.

## 4. E03/E05 subtraction versus conservation

Conservation (E07 target): after tuning and renormalization, for separated tests
$$\lim_{N\to\infty}\sum_x\xi_x^TC\langle B(x)\,O\rangle^{\rm ren}_N=0\ \Longrightarrow\ -\sum(\partial\xi)^TC\langle S^{\rm R}_\mu O\rangle=g\langle Q_\xi O\rangle .$$
E05 (19): $\langle S\,O\rangle$-pairing (1) or force pairing (2) $=$ local high subtraction $+$ residual low coefficient $+$ remainder, remainder $\le\tfrac{576M_6}{6!}Va^6b^{-7}\|f\|_\infty\sum_p|\hat h(p)||p|^6$ (force pairing; $576\to144a$ for the current), $b=N^{-1/8}$; lower-degree coefficients may diverge; normalized step only for $m\ge0$; E05 §8: no convergence or supersymmetry of the low coefficient. It concerns the left side and the force pairing of the route (14); it contains no statement on $\langle B\,O\rangle$ (D1–D6). E03 (9): exact contact $\delta_{xy}\langle\sum_a\gamma(F^a)^2\rangle_m$ of the $\gamma(F)D_W\lambda$ term, $0\le m\le1/2592$ — a D7 identification; E03 states it is not the vanishing of the divergence. Neither controls D1–D6; conservation requires T1$'$ and T2a, T2b.

## 5. Re-derivations

**R1.** $\sum_x\xi_{{\rm cell},x}^TC\,a^{9/2+k}\mathcal O(ax)=a^{-1/2}a^{9/2+k}a^{-4}\int\xi^TC\mathcal O=\int\xi^TC\,a^k\mathcal O$; $\sum_x(\partial^c\xi_{\rm cell})^TCS_{\rm cell}=a^{-1/2}a\,a^{7/2}a^{-4}\int(\partial\xi)^TCS$. $m\gamma(F_{\rm cell})\lambda_{\rm cell}=a^{9/2}a^{-1}m\,\gamma(F)\lambda$.

**R2.** $\tfrac12(T_\mu+T_\mu^\dagger)\lambda=\lambda+\tfrac{a^2}2\nabla_\mu^2\lambda+O(a^4)$ ⇒ $W=-\tfrac{a^2}2\nabla^2+O(a^4)$ ⇒ $\gamma(F_{\rm cell})W\lambda_{\rm cell}=-\tfrac12a^{11/2}\gamma(F)\nabla^2\lambda+O(a^{15/2})$.

**R3.** $u=a\nabla_\mu F$, $u_2=\tfrac{a^2}2\nabla_\mu^2F$, $v,v_2$ likewise for $\lambda$; $T^\dagger=T|_{a\to-a}$: $\tfrac12[(u+u_2)(v+v_2)-(-u+u_2)(-v+v_2)]=uv_2+u_2v$ ⇒ $R_{\rm product}=\tfrac12a^{13/2}\sum_\mu[\gamma(\nabla_\mu F)\gamma_\mu\nabla_\mu^2\lambda+\gamma(\nabla_\mu^2F)\gamma_\mu\nabla_\mu\lambda]+O(a^{17/2})$ (only odd total orders survive).

**R4.** At $U=1$, $M_a=C\otimes\mathrm{ad}T_a$ (symmetric), $N_{\mu a}=C\gamma_\mu\otimes\mathrm{ad}T_a$ (antisymmetric), $\mathrm{ad}(T_a)_{cb}=\epsilon_{abc}$:
$$\lambda^TC\big(X_{(x,\mu),a}D_W+X_{(x-\mu,\mu),a}D_W\big)\lambda=-\lambda_x^TM_a(\lambda_{x+\mu}-\lambda_{x-\mu})+\lambda_x^TN_{\mu a}(\lambda_{x+\mu}+\lambda_{x-\mu})=2\lambda^TN_{\mu a}\lambda-2a\,\lambda^TM_a\partial_\mu\lambda+O(a^2),$$
$\lambda^TN_{\mu a}\lambda=-\epsilon_{abc}\lambda^bC\gamma_\mu\lambda^c$, $\lambda^TM_a\partial\lambda=-\epsilon_{abc}\lambda^bC\partial\lambda^c$:
$$B_{\rm cubic}=-\tfrac{g^2}2(O_T+O_S)+a\,\tfrac{g^2}2\sum_\mu\epsilon_{abc}(\lambda^{bT}C\partial_\mu\lambda^c)\gamma_\mu\lambda^a+O(a^2),\qquad O_T+O_S=0\ (\text{E01 (6)}).$$
Times $a^{9/2}$ for cell fields; $\partial\to\nabla$ at $U\ne1$ (pure-gauge covariance and smooth-background check).

**R5.** $\operatorname{tr}(F_{\rho\sigma}\lambda)=-\tfrac12F^a_{\rho\sigma}\lambda^a$ ⇒ $\sum_a\gamma(F^a)\lambda^a=\sum_{\rho<\sigma}\gamma^{\rho\sigma}F^a_{\rho\sigma}\lambda^a=-2(\chi_E+\chi_B)$ (consistent with CW (5)).

**R6.** $\Pi_{7/2}B=(\tfrac ma+c_E)\chi^E+(\tfrac ma+c_B)\chi^B$ (B08 normalization). Take $c_E-c_B=\kappa a^{-1/2}$ (or $\kappa\ne0$ constant) and $\tfrac ma=-\tfrac12(c_E+c_B)$: T1 and the stated critical condition hold, coefficients $\pm\tfrac\kappa2a^{-1/2}$ (or $\pm\tfrac\kappa2$) do not tend to $0$.

## 6. Acceptance

| clause | status |
|---|---|
| all actual Wilson defects; no collar substitution | met for (19), (21), seam; not met for SLD (7) granularity (O3); no collar language in the table; T1/T2 October import needs the full-domain statement (O9) |
| every rescaling and source derivative shown | not met: D7–D9 rescalings, SLD (7) derivatives, coupling factors (O3–O5) |
| small local coefficients do not imply small normalized sum | met (§2) |
| reviewer comparison with CW, SLD; E03/E05 vs conservation | done here (§§1–4); the note itself does not state the distinction (O14) |
| deliverable: first uncontrolled complete term | met (§3), with O2, O7 |
| deliverable: explicit next target with inherited hypotheses | not met as written (O1 fatal, O2, O9); repairable by T1$'$ |

## 7. Reviewer files

| file | content | result |
|---|---|---|
| `replay/verify_defect_inventory.py` | byte-identical copy (sha256 `5b55fb47f5346f4f0500f809104bd19a1318b4e74963889fe46be93896d0757b`) | JSON identical to the committed one except runtime |
| `check_cubic.py` → `check_cubic.json` | antisymmetrized coefficient tensors (no Grassmann product code): conventions, E01 (6), $B_{\rm cubic}$ at $U=1$, closed form R4, pure-gauge covariance (wrong transport detected: deviation 1.31), smooth-background order | all asserts pass; $|B_{\rm cubic}|/a^{9/2}$ power $1.004$; relative deviation from R4 $6.7\times10^{-3}$ at $a=0.01$, power $0.995$ |
| `check_orders.py` → `check_orders.json` | path-ordered links (32 sub-steps), $E$ by the exact substitution rule of CW (6), analytic continuum targets | error exponents $1.99$–$2.00$ for $F$, $E$, $\partial S$, Wilson term, $R_{\rm product}$ leading term; $R_{\rm Bianchi},R_{\rm force}$ power $1.99$–$2.00$ with nonzero $a^{13/2}$ limit; mass power $-1.00$ |

Run: `python3 -I -B check_cubic.py`, `python3 -I -B check_orders.py` (numpy 2.2.6, Python 3.13.2, under 2 s each).

Not checked: "F gates", "E12", "C14 partial", PR #163 beyond `e07-wilson-cubic-internal-wick.md`.
