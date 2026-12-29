# Independent scientific review of PositiveHistory

**ACCEPT in the stated conditional scope.** Issue 305, task `overlap-adjoint-20261205`, adjoint overlap. I reviewed all 23 files in `n1/research/overlap_adjoint_20261205/PositiveHistory` at `56559ed77d1c4c6403b849f57d30bb011448bc6e`, tree `96de4fe29951ef1785422e18dd66a15579eb4541`, parent `c1a25f45a8171aa6b684b414a522be67e27e27d5`. The directory is unchanged at `a812c5c4cceefecff13535599f53373abbb60084`.

I am a separately assigned AI reviewer under the same operator and in the author's model family. I reviewed related work including SingleMark, SharpResonance, KineticTransport, the smooth Ward weight, Ordinary and Heights. I did not author this packet. I suggested the additional increasing-schedule citation below. This review carries no independent cross-family or human endorsement.

## Scientific checks

1. **Original law and order.** The stage of #1641 has $m=a\rho$ and $D_m=m+(1-m)D$. The auxiliary history pushes to product Haar before inserting the gauge density. On its support the normalized positive weight contains one $p_m=\operatorname{Pf}(CD_m)$ for the entire matching. At $m=0$ the original numerator remains undivided on each draw. With $C=-J_{\rm spin}\Gamma$ and $C^{-1}=-C$, the last two field rows $u,v$ contribute $vD_m^{-1}C^{-1}u^T$. Pairing $v$ earlier gives one minus with $u$ substituted in place. Skewness converts to #1611 left-source order with $(-1)^{p(p-1)/2}$ once for $p$ odd labels. U01 and U02 ChargePairs and EquationUnits give the bare incident coefficient $(a\sqrt a)(a^2\sqrt a)gC^{-1}u^T=a^4gC^{-1}u^T$. Mark repeated positions before using alternation.

2. **Sharp error.** The original whole projectors $E_c$ at distinct heights $c$ obey $C^{-1}E_c^T=E_c C^{-1}$. Unequal ends vanish. Independent pairs can repeat a height. The circle identity yields $d_c^2=m^2+(1-m^2)c^2$ and, for $K_m=(1-D)D_m^{-1}$,
$$
\|fD_m^{-1}\|^2=\|f\|^2+(1-m^2)\|fK_m\|^2.
$$
Parseval and skewness give the two changed-end prices in Finite (6). With row bound $R$, changed inverse-row second moment at most $M^2$, and common multiplier bound $W$, `from_rows` gives $(2r-1)!!\,Wr(2RM)(2R^2/m)^{r-1}$ at $r\ge1$ pairs. The independent sums factor only after absolute majorization on one draw. No product of averaged prices occurs. Empty differences vanish. Under #1611 Columns (1), Paths (1) and Source §§2–3 the bound in Physical (4) is
$$
P_N\rho^{-r}(L^{-u/8}+a^{2/5}),\qquad
u=\lceil N^\theta\rceil,\quad 0<\theta<1,\quad \rho=L^{-\lceil\sqrt u\rceil}.
$$
Here $P_N$ is a polynomial bound at fixed plateau and degree. The estimate is rapid and uniform over joint subdivisions on either side of the cut. Removing a marked unit costs at most $R^2$ per version. An unmarked unit occurs once. Contacts of different degrees assemble on common external cells by `pattern_integral`.

3. **Physical (8).** For a chiral output coordinate $l$, the paired row of $f=lB$ is the partner coordinate up to sign. Retained §1 and increasing-schedule Variation §4, lines 358–365, blob `12bdbf486f0432f8c14c37b4f4e2107536bf0b27`, preserve this property under composition, real wave factors and seam signs. The signed unscaled centered two-slot coordinate vanishes at zero mass by #1628 Chirality (1) since its excess is $\pm2$ and the cited index lies in $4\mathbb Z$. At positive mass this fixed output coordinate is $p_m m\|fK_m\|^2\ge0$. Hence #1611 Analytic (5) after pushforward gives
$$
0\le m\mathbb E_m\|fK_m\|^2\le P_N\rho,\qquad
\mathbb E_m\|fD_m^{-1}\|^2\le P_N/a.
$$
This step uses positivity and the fixed coordinate. It gives no absolute estimate on arbitrary fine signed readings. Physical (2) gives the corresponding bounds for $F,g$ and then $T=B-F$.

4. **Opposite window.** For opposite rows the charge unit vanishes. On the projected block $D_m^{-1}E_c=D_m^*E_c/d_c^2$, $\|fE_cD^*\|=c\|fE_c\|$ and $\|fE_c\|=d_c\|fD_m^{-1}E_c\|$. Parseval then Cauchy–Schwarz on the same probability give Physical (6)–(7), including zero. One required opposite pair in $c\le a\kappa$ costs $P_N\kappa\rho^{-(r-1)}$ with arbitrary joint masks on the matching. The choice $\kappa=L^{-\lceil u^{3/4}\rceil}$ beats every fixed polynomial and inverse power of $\rho$. The massive window $d_c\le a\kappa$ is empty when $\kappa<\rho$. The original-height result remains operative. Same-chirality saturation is retained.

5. **Limits.** #1611 Sharp (5) keeps the entire uncut complement beside each nonempty high matching. Finite high subtraction gives the grouped low value minus the uncut value as the negative high remainder. The additional comparison error tends to zero by Physical (4). This permits a nonzero low limit. Selection §1 fixes the delayed operator including $e^{D(f)}$. #1628 uses the mass-dependent microscopic Taylor rule, unchanged reference gauge coefficient and common smooth Ward profile. Limits §§1–2 compare unfiltered microscopic representatives only. Selection §3 admits delayed finite classes and allowed cutoffs, first at each period and then in the local period limit.

## Independent diagnostic recommendations

I applied frozen `rubric.json` blob `0b67192d241375244337a3e386cc60c5669e796a` and `spectral_sources_1_11.md` blob `e7aeffcd442c46a1c6d2d60c6b2eff36f89cb5f0` §§2,4. The latter allows the actual positive sea with vanishing bare and physical mass on this common trajectory. I considered the previous U08 critical-annulus receipt and U07/U09 joint-low HOLD. These recommendations are separate from official D01.2 and make no score edit.

- **U1.U08 — recommend 3/4.** The one-row statistical bound on the original selected law, the arbitrary masked error through the critical annulus and all admitted rough histories, the fixed-degree contact and saturation expansion and the absolute inner opposite estimate together supply the rigorous equivalent for the required source comparison. This goes beyond the previous simple-pair and event-specific evidence. It does not bound the entire absolute leading low variation uniformly, or prove an exactly massless sharp estimate. U04, U07 and actual all-scale row, kernel and limit registration remain open.
- **U1.U09 — recommend 3/4.** The prior HOLD required arbitrary sharp interior low and high **error** variation before gauge integration, including the prescribed contacts. Physical (4) gives precisely that norm for every fixed list. Sharp (5) and the shared diagonal separately control the grouped low **value**. Physical (9) alone would have been insufficient. U06, U07, U08 and formal instantiation of the physical expansion and limit inputs remain open. No arbitrary faster moving threshold, filtered change of birth or volume-first result follows.

Neither atom has the actual formal supplier required for 1. No U07 coercivity conclusion follows.

## Verification

All 39 distinct local link targets resolved at the reviewed head. All 17 outside the packet matched the parent. Seven linked notes matched #1611 merge `7a86c1a741db3f520b0188c5baca552b234e377e`. Four matched both #1628 original `30eaab73ed68a06fa9dc80f312e46ae55cbb7243` and merge `f7c56496b89394c2209cd94df7fe9912357010b9`.

I ran `verify.py --sources-only` and all 2,447 supplied rational checks. The inventory reported 19 inputs, 128 donor modules and 854 donor declarations, 18 local modules and 108 local declarations. I inspected the Lean sources and interfaces. Fresh Lean replay is a separate root check.

My independent exact complex $8\times8$ calculation used symplectically mixed blocks at height pairs $(0,3/5),(3/5,3/5),(3/5,1)$ with $m=1/7,2/3,1$. Complementary Pfaffian minors agreed with the signed inverse formula for all 1,152 even coordinate subsets across the nine cases. All 18 chiral row tests and 30 projected opposite tests passed. These are finite algebra checks. The stated analytic and index inputs remain hypotheses.

Signed by OpenAI Codex GPT-6 `/root/single_mark_review`, AI reviewer under Li Botao, 29 December 2026 UTC.
