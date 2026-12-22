# Optimize the terminal safe arc before paying physical displacement

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
adjoint overlap C14/C18. Li Botao, operator. OpenAI Codex `/root`,
21 December 2026. Input main
**9e3336f5295d88e1d59377c27a3def0564dbf69b**.

Merged PRs #716--#719 prove a complete-terminal-law fixed-threshold
implication on the safe arc `[pi/4,3pi/4]`.  This note optimizes the safe
arc before applying the same Fisher and displacement argument.  It changes
neither the physical law nor the one-/two-loop saturated reference and does
not use the fine-tag or trajectory claims of open PR #600.

## 1. Reference mass on a variable symmetric arc

For `35/36<c<=1`, retain the reference probability from #718,

\[
 d\tau_{b,c}(\theta)=Z_{b,c}^{-1}
 \cos^2(\theta/2)F_b(\theta)e^{-cW_1(\theta)}d\theta .       \tag{1}
\]

PR #718 extends the #716 estimate uniformly to `35/36<c<=1`:

\[
 \exp\{\operatorname{osc}(cW_1-\log F_b)\}<125.            \tag{2}
\]

Let `mu` be the probability on `(0,pi)` proportional to
`cos^2(theta/2)`.  For every event `E`, bounded perturbation and (2) give

\[
 \tau_{b,c}(E)>\frac1{125}\mu(E).                            \tag{3}
\]

Choose the optimized symmetric arc

\[
 S_*=[\pi/3,2\pi/3].                                        \tag{4}
\]

Because

\[
 \int_0^\pi\cos^2(\theta/2)d\theta={\pi\over2},\qquad
 \int_{\pi/3}^{2\pi/3}\cos^2(\theta/2)d\theta={\pi\over6},
\]

equation (3) gives the uniform strict mass floor

\[
 \boxed{\tau_{b,c}(S_*)>{1\over375}.}                        \tag{5}
\]

The same Holley--Stroock logarithmic-Sobolev coefficient `125` used in
#716--#719 is unchanged.  If `H_(b,c)` is #718's complete physical radial
remainder, #717's projection and Pinsker therefore give

\[
 P_b^{\rm top}(S_*)>{1\over375}
 -\sqrt{{125\over2}E_b^{\rm top}|XH_{b,c}|^2}.               \tag{6}
\]

## 2. All-mode flat gap on the optimized arc

Use #719's exact all-mode estimate

\[
 \|Y_b\|_{\rm op}\le {2\over b+1}
 \left({2\over\sin(\eta/N)}+1\right),\qquad N=32b,\ b\ge3. \tag{7}
\]

On `S_*`, every charged temporal momentum is at distance at least
`eta/N`, now with `eta=pi/3`; neutral modes have a stronger distance.
Since `pi/(96b)<=pi/288`, the bound `sin x>(999/1000)x` from #719 yields

\[
 \|Y_b\|_{\rm op}
 <{384000\over999\pi}{b\over b+1}+{2\over b+1}
 <{384000\over999\pi}<123.                                  \tag{8}
\]

The last inequality follows from `pi>333/106` and
`40704000<123(332667)`.  Consequently every charged and neutral flat mode
obeys

\[
 \boxed{a_b^{\rm fl}(\theta)=s_{\min}(A_b^{\rm fl}(\theta))
 >{1\over\sqrt{1+123^2}}>{1\over124},\quad\theta\in S_*.}    \tag{9}
\]

This is the momentum-uniform free-anchor estimate, not the charged
spatially constant formula.

## 3. Two fixed-threshold consequences

Retain the actual terminal value `a_b=s_min(A_b)` and localize the same
downward displacement to the new arc,

\[
 \Gamma_b=(a_b^{\rm fl}(\Theta_b)-a_b)_+,\qquad
 V_{b,*}^{\rm top}=E_b^{\rm top}[1_{S_*}\Gamma_b^2].         \tag{10}
\]

At the existing physical threshold,

\[
 {1\over124}-{1\over684}={35\over5301}>{1\over152}.          \tag{11}
\]

Thus `Theta_b in S_*` and `a_b<1/684` force `Gamma_b>1/152`, so

\[
 P_b^{\rm top}\{\Theta_b\in S_*,a_b<1/684\}
 <23104V_{b,*}^{\rm top}.                                    \tag{12}
\]

Combining (6) and (12) proves

\[
 \boxed{
 P_b^{\rm top}\{s_{\min}(D_b)\ge1/684\}
 >{1\over375}
 -\sqrt{{125\over2}E_b^{\rm top}|XH_{b,c}|^2}
 -23104V_{b,*}^{\rm top}.}                                  \tag{13}
\]

In particular, with #718's
`c_N=1-3/(4 pi^2 log N)>35/36`,

\[
 \boxed{
 \sqrt{{125\over2}E_b^{\rm top}|XH_{b,c_N}|^2}
 +23104V_{b,*}^{\rm top}\le {1\over750}
 \Longrightarrow
 P_b^{\rm top}\{s_{\min}(D_b)\ge1/684\}\ge {1\over750}.} \tag{14}
\]

For comparison, #719 had reference margin `1/4000` and displacement
coefficient `47524`.  Equation (14) enlarges the admissible total error by
`16/3` and reduces the localized displacement coefficient by more than
`2.05`; the allowed pure-displacement budget is therefore enlarged by more
than `10.96`.  This comparison is like-for-like: `S_*` is contained in
`[pi/4,3pi/4]`, the displacement `Gamma_b` is unchanged, and therefore

\[
 V_{b,*}^{\rm top}\le V_b^{\rm top}.                          \tag{15}
\]

Even after replacing the new localized variance by the old wider-arc
variance, the ratio of sufficient pure-displacement allowances is

\[
 { (1/750)/23104 \over (1/4000)/47524}>10.96.                 \tag{16}
\]

The stronger terminal threshold `1/248` is also available.  Equation (9)
shows that `a_b<1/248` forces `Gamma_b>1/248`; hence

\[
 \boxed{
 \sqrt{{125\over2}E_b^{\rm top}|XH_{b,c_N}|^2}
 +61504V_{b,*}^{\rm top}\le {1\over750}
 \Longrightarrow
 P_b^{\rm top}\{s_{\min}(D_b)\ge1/248\}\ge {1\over750}.} \tag{17}
\]

## 4. Why `pi/3` is the natural deterministic optimum

For a symmetric arc `[eta,pi-eta]`, (3) supplies the base mass
`(1-2 eta/pi)/125`, while the leading large-`b` bound in (7) is
`128/eta`.  If the terminal threshold is chosen at half the certified flat
gap, the leading pure-displacement allowance is proportional to

\[
 \eta^2(1-2\eta/\pi).                                        \tag{18}
\]

Its derivative is `2 eta(1-3 eta/pi)`, so the unique interior maximum is
`eta=pi/3`.  Equations (8)--(17), rather than this asymptotic observation,
are the rigorous finite-`b` statements.

## 5. Stress tests and scope

* **Thermal resonance:** it remains outside `S_*`; no pointwise gap is
  claimed there.  The reference zero helps the entropy estimate but does not
  make accidental kernels rare.
* **Charged saturation:** `F_b` and all exact saturated reference factors
  remain in (1); every charged and neutral flat mode is included in (9).
  Unrestricted deviations stay in `H_(b,c)` and `V_(b,*)^top`.
* **Accidental kernels:** a kernel on `S_*` pays the explicit displacement in
  (12); kernels outside the arc are not controlled by this theorem.
* **Physical law:** `H_(b,c)` is the complete chosen terminal-top density
  remainder, not a soft probe.  The result does not cover arbitrary
  independent source/contact families.
* **Pressure and running:** the extensive clipped-pressure bound supplies
  neither expectation in (14).  No cyclic-growth claim is imported.

The proved results are the optimized reference mass (5), all-mode gap (9),
and complete-law implications (13), (14), and (17).  The physical `L^2` remainder,
`V_(b,*)^top`, C14--C18 closure, coupled trajectory, interacting limit,
ledger and score remain open.  This is not a proof of interacting
normalization and is distinct from open PR #600 with no pooling.

Replay:

```sh
python3 -I -B n1/research/overlap_adjoint_20261205/check_overlap_terminal_safe_arc_optimization_dec21.py
```

