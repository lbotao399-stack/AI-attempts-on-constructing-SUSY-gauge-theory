# E07 Wilson: term-by-term inventory of the defect in the finite Ward identity

Task `E07-wilson`, Issue #16, route Wilson–Majorana, milestone E07 (inventory only). Author: Claude Code (Anthropic); independent AI review: [review/REVIEW.md](review/REVIEW.md), disposition §7. No milestone change is requested.

Pinned sources (commit `255e23b6e4dfc9ea0522f70b12f82e95eaeb534a`, prefix `n1/research/`): `CW` = `stage30_20261124/wilson/ward/current_and_ward.md`; `SLD` = `stage30_20261124/wilson/ward/source_link_derivative.md`; `E01` = `stage30_20261124/wilson/ward/thermal_channels.md`; `E03` = `stage35_20261124/currents/positive_mass_contact.md`; `E05` = `stage35_20261124/currents/local_high_energy_subtraction.md`. Cited, not reused: the E07 packets of PR #163 (`n1/research/shaoyang-verified-evidence-20261126/E07/`), the B08 condition packet of PR #75 (`n1/research/team_20261124/b08/README.md`).

## 0. The identity and the physical normalization

CW (21):
$$-\sum_{x,\mu}(\partial^c_\mu\xi_x)^TC\,\langle S_\mu(x)\,O\rangle=g\langle Q_\xi O\rangle-\sum_x\xi_x^TC\,\langle B(x)\,O\rangle ,$$
CW (19):
$$B=-R_{\rm product}-R_{\rm Bianchi}-R_{\rm force}+m\chi+\gamma(F^a)(W\lambda)^a+B_{\rm cubic},\qquad\chi=\sum_a\gamma(F^a)\lambda^a,$$
$$B_{\rm cubic}(x)=\frac{g^2}4\sum_{\mu,a}\gamma_\mu\lambda^a_x\Big[\lambda^TC\big(X_{(x,\mu),a}D_W+(\mathrm{Ad}\,U^{-1}_{x-\mu,\mu})^{ab}X_{(x-\mu,\mu),b}D_W\big)\lambda\Big],$$
$R$ of CW (8), $W$ of CW (9), $E_\nu$ of CW (7), $S_\mu$ of CW (5); thermal model of CW §1 on $N^4$, $3\mid N$, $|m|\le1/2592$.

Electric/magnetic split in the component normalization of the B08 packet: $\chi=\chi^E+\chi^B$, $\chi^E=\sum_{i,a}\gamma_0\gamma_iF^a_{0i}\lambda^a$, $\chi^B=\sum_{i<j,a}\gamma_i\gamma_jF^a_{ij}\lambda^a$. In the trace normalization of E01 (2), $\chi^E=-2\sum_i\gamma^{0i}\operatorname{tr}(F_{0i}\lambda)$, $\chi^B=-2\sum_{i<j}\gamma^{ij}\operatorname{tr}(F_{ij}\lambda)$ ($\operatorname{tr}(T_aT_b)=-\tfrac12\delta_{ab}$).

Physical normalization (CW §1, §5; E05 §1; E01 §2; checked in review R1–R3): $a=\ell/N$,
$$\lambda_{\rm cell}=a^{3/2}\lambda,\ \ \xi_{\rm cell}=a^{-1/2}\xi,\ \ F_{\rm cell}=a^2F+O(a^4),\ \ E_{\rm cell}=a^3\nabla^\mu F_{\mu\nu}+O(a^5),\ \ \partial^c=a\partial+O(a^3),\ \ W=-\tfrac{a^2}2\nabla^2+O(a^4),\ \ m=a\,m_{\rm phys},$$
$$X_{(x,\mu),a}=a^3\,\frac{\delta}{\delta A^a_\mu(x)}\ \text{(leading order; } U\to e^{tT_a}U\text{ shifts }A^a_\mu\text{ on one link by }t/a,\ \delta f=\textstyle\sum_xa^4\frac{\delta f}{\delta A}\delta A).$$
$\sum_\mu\partial^c_\mu S_{\mu,\rm cell}=a^{9/2}\partial^\mu S_\mu+O(a^{13/2})$. A term $a^{9/2}a^k\mathcal O_{9/2+k}$ of $B$ contributes $\int\xi^TC\langle a^k\mathcal O_{9/2+k}O\rangle$; $k$ is the **classical order** (smooth fields, tree level). Couplings: CW uses $U=e^{aA}$ with weight $e^{-S_W/g^2}$, so $F=gF_{\rm can}$; dividing (21) by $g$ (canonical current $S/g$) the rows D1, D2, D4–D7 carry $g^0$ in canonical fields and D3 carries $g^1$; in the variables of CW every defect row of (21)$/g$ carries $g_N^{-1}=(\log N/K)^{1/2}$ times fields that are $O(g)$.

## 1. Inventory

| # | term | source | classical order $k$ | feeds (E01 basis) | required estimate | existing control and scope |
|---|---|---|---|---|---|---|
| D1 | $m\chi$ | CW (19) | $k=-1$ at fixed lattice $m$: $\tfrac ma(\chi^E+\chi^B)$; $k=0$ for $m=a\,m_{\rm phys}$ | $\chi^E,\chi^B$; at $k=0$ their mass descendants | (N) below for the subtracted sum; cancellation of the power-divergent part with the $\chi$-projection of D2–D6 (critical mass) | B08 condition RC (PR #75): one probe $\chi(0)$, two functionals $\ell_1,\ell_2$, $\mathfrak m=m+\hat\mu$; E03, E05 only for $m\ge0$ (E05 §8) |
| D2 | $\gamma(F)(W\lambda)$ | CW (19), (9) | $k=1$: $-\tfrac12a^{11/2}\gamma(F)\nabla^2\lambda$ | $\chi^E,\chi^B$ (power-divergent), twelve derivative operators, $O_T$ | (N) | none |
| D3 | $B_{\rm cubic}$ | CW (18), (19) | coincident part $-\tfrac{g^2}2(O_T+O_S)=0$ (E01 (6)); remainder $k=1$: $a^{11/2}\tfrac{g^2}2\sum_\mu\epsilon_{abc}(\lambda^{bT}C\nabla_\mu\lambda^c)\gamma_\mu\lambda^a$ from the identity-spin (Wilson) part of $XD_W$ (review R4) | $O_T$, derivative operators, $\chi^E,\chi^B$ through contractions | (N) | PR #163: symmetry obstruction and signed measurement of the one-internal-pair channel; no estimate |
| D4 | $-R_{\rm product}$ | CW (8) | $k=2$: $\tfrac12a^{13/2}\sum_\mu[\gamma(\nabla_\mu F)\gamma_\mu\nabla_\mu^2\lambda+\gamma(\nabla_\mu^2F)\gamma_\mu\nabla_\mu\lambda]$ (review R3) | as D2 | (N) | none |
| D5 | $-R_{\rm Bianchi}$ | CW (8) | $k=2$ (clover Bianchi defect) | as D2 | (N) | none |
| D6 | $-R_{\rm force}$ | CW (8), (7) | $k=2$ (Wilson force minus clover divergence) | as D2 | (N) | none |
| D7 | contact $g\langle Q_\xi O\rangle$ | CW (21), (15), (22) | exact. Rescaling: $Q_\xi\lambda_{\rm cell}=-g^{-1}\gamma(F_{\rm cell})\xi_{\rm cell}=a^{3/2}(-g^{-1}\gamma(F)\xi)$; link tangent $v_{\rm cell}=a\cdot(\tfrac g2\lambda^TC\gamma_\mu\xi+\dots)$ (CW §5); the contact is the continuum $\delta_\xi O$ at the same normalization as $O$. $=0$ iff $\xi$ vanishes on every site of $O$ and on both endpoints of every link on which $O$ depends; odd sources on the left change sign (22) | coincident Schwinger terms | E12 | exact contact formula E03 (8)–(9) for the $\gamma(F)D_W\lambda$ term; CW (13) belongs to the separated identity (14), not to (21) |
| D8 | thermal seam | CW §5, (21) | $0$ for smooth antiperiodic $\xi$ (patch-supported); present for $\xi$ constant on a fundamental interval | global charge | F gates | exact |
| D9a | $(Xw)[K_{12}M_0+M_2(r_1,r_2)]$ | SLD (7) | lifted-Pfaffian derivative; $Xw=\tfrac12w\operatorname{Tr}[G\,XL]$ | blocked form of D3 contractions and of the force term | estimates of D1–D6 in this form | exact |
| D9b | $w(XK_{12})M_0$ | SLD (6), (7) | $XK_{12}=(XF_1)GC^{-1}F_2^T-F_1G(XL)GC^{-1}F_2^T+F_1GC^{-1}(XF_2)^T$ | $XF_s$: source-row derivatives (D7), current row; $XL$: D3 | as above | exact |
| D9c | $-\tfrac12wK_{12}\sum(XA)_{ij}M_2(e_i,e_j)$ | SLD (7) | coarse-action derivative | D3 (coarse contraction) | as above | exact |
| D9d | $wM_2(Xr_1,r_2)$, $wM_2(r_1,Xr_2)$ | SLD (6), (7) | mean-row derivatives | D7, D3 | as above | exact |
| D9e | $-\tfrac12w\sum(XA)_{ij}M_4(e_i,e_j,r_1,r_2)$ | SLD (7) | four-position minor; nonzero on corank-four strata (SLD (8)) | D3 one-internal-pair channel (PR #163) | must not be deleted on a Pfaffian zero | exact |
| D9f | $XQ$ parts of $XL$, $XD'$, $Xr_s$ | SLD (6) | cancel in the total, since $P_2$ equals the unblocked coefficient for every coisometry $Q$ (review O3) | — | none | exact |
| D10 | measure divergence | CW (16) | $\sum_aX_{(x,\mu),a}v^a_{x\mu}=0$ | — | none | exact |
| D11 | source normalization | CW (3) | hopping-source rows carry $(2\kappa)^{-1/2}$; blocked rows $Q\lambda/\sqrt3$, precision $3C$, $3^{-6V_c}$ (SLD §2) | — | none (constant factors) | exact |
| D12 | seam signs in the hopping terms | CW (2) | part of $D_W$; no additional term | — | none | exact |

Each row is multiplied by $X=a^3\delta/\delta A$ for every link derivative in D9 (at leading order the total $XP_2$ is $a^3$ times the physical functional derivative of $P_2$).

**(N) Required bound.** For each $i\in\{1,\dots,6\}$, after the subtractions of §3–§4, separated tests and the normalized expectation $\langle\cdot\rangle_N$ of the thermal model at the tuned bare mass:
$$\Big|\sum_x\xi_x^TC\,\big\langle(D_i-\text{subtractions})(x)\,O\big\rangle_N\Big|\le\varepsilon_N\,\|\xi\|_{(k)}\,\|O\|,\qquad\varepsilon_N\to0,$$
$\|\xi\|_{(k)}$ a test seminorm of the type of E05 ($\|f\|_\infty\sum_p|\hat h(p)||p|^6$), $\|O\|$ the normalized physical source norm of the C14 class. No row of the table has such a bound at negative bare mass.

**E03/E05 versus conservation.** E05 (19) splits the complete current pairing (or the force pairing) into a local high-energy subtraction, whose coefficients may diverge, a residual low coefficient and a vanishing remainder; it holds after normalization only for $m\ge0$ and says nothing about $\langle BO\rangle$. E03 (9) is the exact contact of the $\gamma(F)D_W\lambda$ term (a D7-type identification). Neither is a conservation statement; neither controls D1–D6.

## 2. Why the classical order is not a control

HEURISTIC (power counting; not proved here). In the interacting measure an inserted $a^k\mathcal O_{9/2+k}$ has components along every operator of dimension $\le9/2$ of the same symmetry: along $\chi^E,\chi^B$ with coefficients $O(a^{-1})$ (times couplings), along the dimension-$9/2$ classes with $O(1)$ coefficients, plus an irrelevant remainder. Hence D2–D6 contribute to the same two power-divergent channels and to the same finite classes; only totals with D1 enter, and a small $a^k$ alone does not make the normalized source-weighted sum small.

## 3. First uncontrolled complete term

The dimension-$7/2$ projection of the complete defect at the critical bare mass,
$$\Pi_{7/2}B=\Big(\frac ma+c_E\Big)\chi^E+\Big(\frac ma+c_B\Big)\chi^B\quad\text{(physical units, component normalization)},$$
$c_E,c_B$ the total power-divergent projections of D2–D6 (finite-$N$ definition in §4). Reasons: (i) it is the only power-divergent part of $B$; (ii) its vanishing is the zero-soft-mass condition (B08); (iii) at negative bare mass no normalized source estimate for any row is available (E05 §8; C14 partial); (iv) the thermal group allows $c_E\ne c_B$ (E01 §2) while there is one tuning parameter.

Scope of "negative": the critical bare mass is negative only at the formal one-loop level ($[g^2]m_{\rm crit}=-0.65143$, PR #64, open); B08 obtains negativity of critical windows conditionally (its input W2). For the formal value to lie in $|m|\le1/2592$ one needs $g^2<5.92\times10^{-4}$.

## 4. Next targets

**Finite-$N$ definition.** Lemma 1 of the B08 packet at separation $t$, probes $P\in\lbrace\chi^E(0),\chi^B(0)\rbrace$, functionals $\ell_1=\operatorname{tr}(C\cdot)$, $\ell_2=\operatorname{tr}(C\gamma_0\cdot)$: with $s_i^P,\tau_i^P,b_i^P$ as in B08 §2 and $c_i^{E,P}=\ell_i(\mathcal G^{\chi^E}_P)$, $c_i^{B,P}=\ell_i(\mathcal G^{\chi^B}_P)$, the four equations
$$b_i^P=A\,\tau_i^P+\hat\mu_E\,c_i^{E,P}+\hat\mu_B\,c_i^{B,P}+r_i^P,\qquad i=1,2,\ P\in\lbrace\chi^E(0),\chi^B(0)\rbrace,$$
define $(A,\hat\mu_E,\hat\mu_B)$ by any three of them with nonzero $3\times3$ minor and the residual $r_N$ of the fourth. (Running the one-probe B08 construction separately with each probe gives $\hat\mu^{(P)}=w^{(P)}\hat\mu_E+(1-w^{(P)})\hat\mu_B$, whose difference can vanish while $\hat\mu_E\ne\hat\mu_B$; review O2.) Then $c_{E,B}=\hat\mu_{E,B}/a$ in physical units, and $\mathfrak m_{E,B}=m+\hat\mu_{E,B}$.

**Target E07-T1 (one tuning removes both channels).** Inherited: the pinned model CW §1 on $N^4$, $3\mid N$ (the October lattice family is a different family; its use needs the scope decision of Issue #122, and any October import must keep the full compact Wilson domain, not admissibility indicators); $g_N^2=K_0/\log N$; masses in a window $J_N\subseteq[-\tfrac1{2592},\tfrac1{2592}]$ with the hypotheses H1–H6 of the B08 packet (H6 open); sharp timeslice probes as in B08 Lemma 1. To be proved:
- (T1w) $\hat\mu_E(N)-\hat\mu_B(N)\to0$: no power-divergent electric/magnetic splitting;
- (T1s) for separations $\sqrt N\ll t_N\ll N$ (e.g. $t_N=N^{3/4}$, so that the dimension-$11/2$ shift $O(t^{-2})$ of B08 §2 satisfies $Nt_N^{-2}\to0$): $N|\hat\mu_E(N)-\hat\mu_B(N)|\to0$ and $Nr_N\to0$.
With (T1s), the B08 condition $N\mathfrak m_N\to0$ for the common tuned mass removes both channels in physical units. A counterexample to the weaker formulation of the first version: $c_E-c_B=\kappa a^{-1/2}$ satisfies $a|c_E-c_B|\to0$ while $\pm\tfrac12(c_E-c_B)$ diverges (review O1).

Heuristic support (not proved): $\hat\mu_{E,B}$ are short-distance coefficients of a hypercubic-invariant local action; the thermal boundary condition enters through finite-size effects at each scale $s$ of order $e^{-c\ell/s}$. This supports (T1w). It does not support (T1s) at $t=N/3$, where thermal effects of order $1/\ell$ in physical units are expected; this is why (T1s) is posed at physical separations $at_N\to0$. A failure of (T1s) at such separations would be an obstruction to E07 on this regulator with one tuned parameter.

**Target E07-T2 (after the power-divergent channel).**
- (T2a) The total coefficients of the two residual classes of E01 §5 (representatives $A_3$, $O_T$), which no current redefinition, Bianchi or equation-of-motion relation removes, vanish in the limit: a signed cancellation.
- (T2b) After subtracting $\Pi_{7/2}B$, the dimension-$9/2$ redefinitions and (T2a), the normalized remainder of D2–D6 satisfies (N): an insertion-transport statement (digest `06_observables_uv_limit.md` of `n1/research/october_recovery_20261125/`, extended to Grassmann labels, route W-Oct W5).

## 5. Replay

```sh
python3 -I -B verify_defect_inventory.py
```

Output `defect_inventory_verification.json` (numpy; under 1 s).

- Part 1: two smooth SU(2) backgrounds $U_{x,\mu}=\exp(aA_\mu(x+\tfrac a2\hat\mu))$ and smooth $\lambda$, $a=0.2,0.1,0.05,0.025$. CW (10) holds at every spacing to relative $4\times10^{-14}$. This identity check is insensitive to the force $E$ (it cancels between the force term and $R_{\rm force}$), to the clover normalization and to the choice of orthogonal transport; those are tested by the fitted orders below and independently by the reviewer (`review/check_orders.py`: exact substitution rule of CW (6), path-ordered links, coefficients of $F$, $E$, $\partial S$, Wilson term and $R_{\rm product}$ with $O(a^2)$ errors). Fitted powers (fit on $a\le0.1$):

| term | $\partial^cS$ | force | $\gamma(F)D_W\lambda$ ($m=a\,m_{\rm phys}$) | $m\chi$, lattice $m$ | $m\chi$, $m=a\,m_{\rm phys}$ | $\gamma(F)W\lambda$ | $R_{\rm product}$ | $R_{\rm Bianchi}$ | $R_{\rm force}$ |
|---|---|---|---|---|---|---|---|---|---|
| power | $-0.01$ | $0.00$ | $\pm0.02$ | $-1.00$, $-1.01$ | $0.00$, $-0.01$ | $0.99$ | $1.99$ | $1.98$, $1.99$ | $1.98$, $1.99$ |

- Part 2: exact Grassmann algebra, $U=\mathbf 1$, $g=1$. E01 (6): $O_S=-O_T$, $O_E=O_T$, $O_B=-O_T$ exactly, largest coefficient of $O_T$ equal to $4$ (12 generators). $B_{\rm cubic}$ with a site-independent field: all coefficients $0$. With $\lambda_y=\lambda+y_1\eta$ (24 generators): 84 nonzero monomials (21 per spin component), all of $\eta$-degree $1$, largest coefficient $1$.

Classical, smooth-field checks of the table; nothing about the interacting measure.

## 6. Status

| item | content | status |
|---|---|---|
| §1 table | every term of CW (19), (21), SLD (7), the zero rows CW (3), (16), seam | complete at the pinned commit |
| orders $k$ | D1–D6 | checked on smooth backgrounds (§5; review R1–R4) |
| D3 coincident cancellation | Fierz E01 (6), colour antisymmetry | checked exactly (§5; review `check_cubic.py`) |
| (N) | form of the required bound | stated; no row satisfies it at negative mass |
| §2 | power counting | heuristic |
| §3 | first uncontrolled complete term | identified, with the scope of "negative" |
| T1 (finite-$N$ definition, T1w, T1s), T2a, T2b | next targets | stated with inherited hypotheses; not proved |

Excluded: no E07 completion, no renormalized Ward identity, no statement about the interacting values of $\hat\mu_E,\hat\mu_B$.

## 7. Review record

Independent AI review (Claude Code subagent distinct from the author): [review/REVIEW.md](review/REVIEW.md), checks `review/check_cubic.py`, `review/check_orders.py`, byte-identical replay in `review/replay/`. Findings and disposition:

| # | severity | finding | disposition |
|---|---|---|---|
| O1 | fatal (T1) | first T1 ($a|c_E-c_B|\to0$) does not remove both channels; counterexample $c_E-c_B=\kappa a^{-1/2}$ | T1 replaced by T1w/T1s with the physical-units condition and short separations |
| O2 | gap | $c_E,c_B$ undefined at finite $N$; separate one-probe runs do not separate them | finite-$N$ system of four equations for $(A,\hat\mu_E,\hat\mu_B)$ |
| O3 | gap | SLD (7) groups not tabulated | rows D9a–D9f, with the $XQ$ cancellation |
| O4 | gap | no exact source norm; couplings untracked | bound (N); coupling factors in §0 |
| O5 | gap | D7 rescaling and support condition | D7 row rewritten; E03 (8)–(9) cited; CW (13) scope corrected |
| O6 | gap | T2 omitted the residual classes | T2a added |
| O7 | minor | mass coefficient normalization ($-2$ in trace form) | component normalization of B08 adopted, conversion stated |
| O8 | minor | "critical mass negative" stated as fact | qualified in §3 |
| O9 | minor | T1 inherited hypotheses incomplete; October family; sharp probes | listed in §4 |
| O10 | minor | §2 labelled DERIVED | relabelled HEURISTIC |
| O11 | minor | monomial count 304 vs 84; no separate Fierz or $\eta$-degree check | script counts nonzero monomials and checks E01 (6) and the $\eta$-degree |
| O12 | minor | identity check insensitive to $E$, clover and transport | stated in §5; reviewer's independent check cited |
| O13 | minor | exact zero rows missing | D10–D12 |
| O14 | minor | E03/E05 vs conservation not stated | paragraph in §1 |
