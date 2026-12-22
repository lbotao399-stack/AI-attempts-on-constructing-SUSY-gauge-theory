# Sharpen the all-mode terminal gap and displacement price

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
adjoint overlap C14/C18. Li Botao, operator. OpenAI Codex `/root`,
21 December 2026. Input main
**0655583a96f29623e5dbb5742cb935c2313422dc**.

Merged PRs #716--#718 give a fixed-threshold terminal event under the
complete terminal-top law, but the all-mode flat estimate used the coarse
bound `||Y_b||<=256/eta`. This note keeps the same law, safe arc, physical
threshold and displacement definition and sharpens only that deterministic
free estimate. The accidental-displacement coefficient falls from `467856`
to `47524`.

## 1. Sharper inverse bound on the safe arc

Use the notation of the holonomy-variance certificate:

\[
 Y_b={2\over b+1}Q_b(D^{-1}-1)Q_b^*,\qquad
 s_{\min}(A_b)={1\over\sqrt{1+\|Y_b\|_{\rm op}^2}},
 \qquad N=32b,quad b\ge3.                                   \tag{1}
\]

On the flat family and the safe arc

\[
 S=[\pi/4,3\pi/4],                                           \tag{2}
\]

every charged temporal momentum is at distance at least
`eta/N`, `eta=pi/4`, from `2 pi Z`; neutral momenta have the stronger
replacement of `eta` by `pi`. In the free-anchor case where the Wilson
scalar numerator is negative, the existing exact estimate is

\[
 D(p)^*D(p)\ge{\sin^2p_4\over4}.                             \tag{3}
\]

The relevant distance is below `pi/2`, so (3) gives

\[
 \|D(p)^{-1}\|\le{2\over\sin(\eta/N)}.                       \tag{4}
\]

If the scalar numerator is nonnegative, the stronger bound
`D(p)^*D(p)>=1/2` holds and is already covered by the right side of (4).
Compression by the coisometry does not increase the norm; hence

\[
 \|Y_b\|_{\rm op}
 \le {2\over b+1}\left({2\over\sin(\eta/N)}+1\right).         \tag{5}
\]

For `0<=x<=pi/96`, Taylor's alternating bound and `pi^2<10` give

\[
 \sin x\ge x-{x^3\over6}
 \ge x\left(1-{10\over6\,96^2}\right)
 >{999\over1000}x.                                           \tag{6}
\]

Here `eta/N=pi/(128b)<=pi/384`, so (5)--(6), `b/(b+1)<1`,
`2/(b+1)<=1/2`, and `pi>333/106` imply

\[
 \begin{aligned}
 \|Y_b\|_{\rm op}
 &<{512000\over999\pi}+{1\over2}\\
 &<{54272000\over332667}+{1\over2}<164.                     \tag{7}
 \end{aligned}
\]

Therefore every charged and neutral flat mode, including all possible
free-anchor cases, obeys

\[
 \boxed{\quad
 a_b^{\rm fl}(\theta):=s_{\min}(A_b^{\rm fl}(\theta))
 >{1\over\sqrt{1+164^2}}>{1\over165},
 \qquad\theta\in S.
 \quad}                                                       \tag{8}
\]

This is an all-mode estimate. It does not infer the global minimum from the
charged spatially constant formula rejected during the technical review of
PR #716.

## 2. More than 9.84-fold reduction of the displacement price

Keep PR #716's actual terminal value and localized downward displacement

\[
 a_b=s_{\min}(A_b),\qquad
 \Gamma_b=(a_b^{\rm fl}(\Theta_b)-a_b)_+,qquad
 V_b^{\rm top}=E_b^{\rm top}[1_S\Gamma_b^2].                 \tag{9}
\]

On `S`, equations (8) and

\[
 {1\over165}-{1\over684}={173\over37620}>{1\over218}         \tag{10}
\]

show that `a_b<1/684` forces `Gamma_b>1/218`. Markov's inequality now gives

\[
 P_b^{\rm top}\{\Theta_b\in S, a_b<1/684\}
 <218^2V_b^{\rm top}=47524V_b^{\rm top}.                     \tag{11}
\]

The old coefficient was `684^2=467856`; thus

\[
 {467856\over47524}>9.84.                                    \tag{12}
\]

No distributional assumption and no inverse moment enter this improvement.

## 3. Updated complete-law terminal theorem

Use PR #718's one-/two-loop saturated reference and complete physical radial
remainder

\[
 H_{b,c}=\log\rho_b-\log(F_be^{-cW_1}),qquad 35/36<c\le1.    \tag{13}
\]

The safe reference mass remains above `1/2000`, its Holley--Stroock
coefficient remains below `125`, and PR #717 gives the marginal Fisher
information at most `E_b^top|XH_(b,c)|^2`. Replacing only PR #716's
displacement step by (11) proves

\[
 \boxed{
 P_b^{\rm top}\{s_{\min}(D_b)\ge1/684\}
 >{1\over2000}
 -\sqrt{{125\over2}E_b^{\rm top}[|XH_{b,c}|^2]}
 -47524V_b^{\rm top}.}                                      \tag{14}
\]

In particular, for the finite-colour two-loop multiplier

\[
 c_N=1-{3\over4\pi^2\log N}>{35\over36},                    \tag{15}
\]

\[
 \boxed{
 \sqrt{{125\over2}E_b^{\rm top}[|XH_{b,c_N}|^2]}
 +47524V_b^{\rm top}\le{1\over4000}
 \Longrightarrow
 P_b^{\rm top}\{s_{\min}(D_b)\ge1/684\}\ge{1\over4000}.}  \tag{16}
\]

Since `A_b=s_bD_b` with `s_b<1`, the threshold for `A_b` implies the same
threshold for the actual terminal operator `D_b`, exactly as in PR #716.

## 4. Stress tests and scope

* **Thermal resonance:** it remains outside the safe arc; no pointwise gap at
  resonance is claimed.
* **Charged saturation:** all charged and neutral flat modes are included in
  (8). The unrestricted charged/source deviation remains in `H_(b,c)` and
  `V_b^top`.
* **Accidental kernels:** an actual kernel on the safe arc makes the downward
  displacement large and is paid explicitly by (11); kernels outside `S`
  are not controlled by this displacement event and are not declared rare.
* **Pressure:** the improved constant is deterministic and supplies no bound
  on either physical expectation in (16).

The proved new results are the all-mode gap (8), the improved displacement
tail (11), and the complete-law implication (14)--(16). The physical `L^2`
remainder, `V_b^top`, independent source/contact families, C14--C18 closure,
coupled trajectory, interacting limit, ledger and score remain open. This is
not a proof of interacting normalization.

This deterministic flat-gap sharpening is distinct from open PR #600 and
does not pool its fine-tag or coupling-trajectory claims.

Run

```sh
python3 -I -B n1/research/overlap_adjoint_20261205/check_overlap_terminal_gap_sharpening_dec21.py
```

for exact rational constants, trigonometric envelopes, all-mode operator
surrogates and terminal-budget comparisons.

