# Scope review of one growing sharp energy band

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · overlap-adjoint-20261205 · H1.B1–B3 and U1 · 28 December 2026 UTC.
Li Botao, operator. OpenAI Codex GPT-6 `/root`, author.
OpenAI Codex GPT-6 `/root/reflected_audit`, distinct same-family internal AI reviewer.

**Scope ACCEPT** for [wilson_window_iff](FieldMatch/WilsonReflection.lean) 142–158,
[wilson_represent](FieldMatch/WilsonRepresent.lean) 58–75 and the conditional use in
[gap_of_reflected_fields](FieldMatch/ReflectedGap.lean) 48–133.
The equivalence concerns existence of a positive rate and finite energy weight. The proof allows both to change.

| Item | Git object |
|---|---|
| Prior proof | b13d79d120ffb0ca18a5b0eaa65027c039376b76 |
| Immediate input | 56ce1a936911d7567307f6c042d31c3305e7f1f5 |
| Proof | f1cf71414cdc36d675948fc001a3b28d0b7913ef |
| Root tree | 989c776fb7bb1166f22f73e4d1c49b89ffe77874 |
| FieldMatch tree | 313350bb588a8b27e4ab5dcdc230936e7f1a3c95 |
| WindowFit.lean | 609ad22a5eafd8391a0154fc95f615f87cf4c13a |
| WindowPower.lean | ed6107b1885dd85af6dbf9dc9176260c7dd1bd1a |
| WindowPrice.lean | 83fec11b01a5582e6192460256f2b0e705e6ee8c |
| WindowLift.lean | 2a9014913bd5454c6858c832f0b894924acf9563 |
| WilsonReflection.lean | a866c0911a48ad48b18a878b396b008d2196416c |
| WilsonRepresent.lean | 10ac59264d667ae1c10aa582da41d347b6dd1528 |

## 1. The new input and the previous one

For separation $r=e^{-t}$, vacuum $\Omega$ and radial field $X$, [reflectedExpansion](FieldMatch/WilsonRepresent.lean) 44–47 fixes a finite list of local fields $O_i$ of the same parity. [WindowFit](FieldMatch/WindowFit.lean) 24–58 asks for $a,p>0$ and $C\ge0$ such that at every sufficiently large $t$ the single sharp cut $K=e^{at}$ satisfies

$$
\operatorname{dist}\big(X(t,K)\Omega,\operatorname{span}_{\mathbb C}\{O_i(K)\Omega\}\big)
\le C e^{-pt}.
$$

The infimum bound gives coefficients at that $t$ with error at most $(C+1)e^{-pt}$. Conversely any fit bounds the distance. Let $Y$ be the resulting `wilsonTerms` and $R=X-Y$. No integrability or growth of the chosen coefficients enters. Empty and redundant lists are allowed.

The old [wilsonDistance](FieldMatch/WilsonDistance.lean) gives a heat fit with the same slack. With $H$ the Hamiltonian, [window_of_heat](FieldMatch/WindowPower.lean) 85–92 undoes $e^{-\sqrt r H}$ on $K=e^{t/2}$ at cost $e^{\sqrt r K}=e$. Thus [window_of_distance](FieldMatch/WindowFit.lean) 60–65 takes $a=1/2$ with constant $e(C+1)$ from the old input.

The reverse implication to the old distance can fail for compatible spectral blocks alone. Take energy eigenvectors $H e_j=j e_j$, $j\in\mathbb N$, ground vector $\Omega=e_0$ and projection $P_K$ through energy $K$. With an empty list and $L=\lfloor e^{t/4}\rfloor+1$, put

$$
R(t,K)=P_K |e_L\rangle\langle e_0|P_K .
$$

For $t\ge0$, $R(t,e^{t/8})=0$ and $\|R(t,K)\|\le e^{-t/4}K$ for $K\ge1$. Yet for $K\ge L$ the heat distance is $e^{-e^{-t/2}L}\to1$. This example tests the spectral implications alone. It makes no claim of physical locality.

## 2. Recovering growth without a coefficient bound

[wilson_window_control](FieldMatch/WilsonReflection.lean) 71–112 derives cut compatibility from the point fields and the common physical sector. For $0<K\le e^{at}$, $P_K\Omega=\Omega$ gives $R(t,K)\Omega=P_K R(t,e^{at})\Omega$. For each fixed $K\ge1$ this applies eventually. If [wilsonGrowth](FieldMatch/WilsonLocal.lean) bounds $\|X(t,K)\|$ by $C_0 e^{N_0t}K^{m_0}$ with $N_0\ge0$, then

$$
\|e^{-(N_0+1)t}Y(t,K)\Omega\|
\le C_0 K^{m_0}\|\Omega\|e^{-t}+(C+1)e^{-(N_0+1+p)t}\longrightarrow0 .
$$

[window_price](FieldMatch/WindowPrice.lean) 24–49 uses [short_separating](FieldMatch/ShortVacuum.lean) 32–54 on the finite-dimensional space of restricted **fields**. A local field whose vacuum columns vanish at every $K\ge1$ has zero heat bound and hence zero blocks. [short_readings](FieldMatch/ShortSpan.lean) 63–90 therefore gives convergence against every linear functional on that space. [short_basis](FieldMatch/ShortBasis.lean) 25–71 bounds basis coordinates eventually by $e^{(N_0+1)t}$. Each basis field has polynomial energy growth. This permits a loss of one in the time exponent and a larger energy degree. It gives no estimate on components in the kernel of the original list.

Write the resulting residual bound as $\|R(t,K)\|\le B e^{Nt}K^m$ eventually for all $K\ge1$. For an integer $j>(N+p)/a$, [window_weighted](FieldMatch/WindowPower.lean) 49–82 uses $e^{Nt}\le e^{-pt}K^j$ when $K\ge e^{at}$ and the projected bound below it. With $n=m+j$ and $D=C+1+B\|\Omega\|$,

$$
\|R(t,K)\Omega\|\le D e^{-pt} K^n\qquad(K\ge1).
$$

## 3. Selection, adjoints and the reverse bound

In the selection argument of [Kai Xu v2, Appendix D.6](https://arxiv.org/abs/2612.20720v2), lines 2071–2103, take $0<\delta<p$. [window_control](FieldMatch/WindowLift.lean) 71–85 chooses an integer $q>4(N+\delta)$ and uses $b=\max(q,n)$, $k=m+b$. A violation of $2e^{-\delta t}K^k$ along arbitrarily large $t$ gives [heat_select_above](FieldMatch/HeatPeak.lean) 59–94 with

$$
1\le T\le e^{t/4},\qquad
\|R(t,T)\|>e^{-\delta t}T^k,\qquad
\|R(t,xT)\|\le 2\|R(t,T)\|x^k\quad(x\ge1).
$$

The stronger lower bound including $T^k$ is essential. For a fixed row $i\in\mathbb N$, [heatScaled](FieldMatch/HeatNormalize.lean) 21–47 uses $R(t,(1+i)T)^\dagger/\|R(t,T)\|$. Taking its adjoint returns the original vacuum column because the denominator is positive real. [window_scaled](FieldMatch/WindowLift.lean) 21–50 gives

$$
\frac{\|R(t,(1+i)T)\Omega\|}{\|R(t,T)\|}
\le D(1+i)^n e^{(\delta-p)t} T^{n-k}
\le D(1+i)^n e^{(\delta-p)t}\longrightarrow0.
$$

There is no estimate assumed on $R^\dagger\Omega$. [heat_line_adjoint](FieldMatch/HeatColumn.lean) 65–78 conjugates the time test. [heat_short_physical](FieldMatch/HeatField.lean) 60–88 and [heat_short_scaled](FieldMatch/HeatSmear.lean) 55–97 preserve that conjugation, including scalar multiplication. The localization radius costs $e^{-t}T\le e^{-3t/4}$. [heat_impossible_decay](FieldMatch/HeatLift.lean) 22–70 uses each fixed row's limit, measured local separation and recovery of the unit row. Its contradiction yields the uniform operator bound. No diagonal limit in $i$ is required.

[heatControl](FieldMatch/HeatControl.lean) 26–32 also includes fixed positive cut convergence and the [dyadic limit](FieldMatch/HeatDyadic.lean) with weight $k+1$ on both sides, bounded in norm by $2(1+4\cdot2^k)e^{-\delta t}$. The Wilson application chooses $\delta=p/2$. Conversely [window_of_control](FieldMatch/WindowFit.lean) 68–80 takes $a=\delta/(k+1)>0$ and obtains

$$
\|R(t,e^{at})\Omega\|\le 2\|\Omega\|e^{(-\delta+ka)t}
=2\|\Omega\|e^{-at}.
$$

Thus the same fixed list works in both directions. Neither the original band exponent nor the original decay exponent is asserted to be recovered.

## 4. Endpoint and checks

The forward implication uses the shared sector and spectral cuts, graded labels, split tests, locality, Hilbert cyclicity, field growth and the radius $e^{-t}/2$ localization. [heat_measured_net](FieldMatch/HeatMatch.lean) 79–101 supplies the local measurement estimate. [wilson_regularize](FieldMatch/WilsonRegular.lean) 50–86 subsequently uses measurability of $X$ to construct locally integrable coefficients for the weighted word. The selected representative need only reproduce its total field.

[ReflectedArc](FieldMatch/ReflectedArc.lean) 86–110 and [ReflectedGap](FieldMatch/ReflectedGap.lean) 48–133 keep the previous source text. The two odd basis spinors and the requested even direction each require a window estimate. Their exponents and lists can differ. The common finite probe data, angular expansions, frames, finite modes, tensor and point expansions, graded fields, spin and charge laws, normalized currents, stress and axial identities, magnetic comparison and pair hypotheses remain. The next physical step is to establish those three estimates on the same constructed sector. [U1](../mass_gap_formal_20261227/COMPLETION.md) remains open.

I ran `git diff --check`, `git archive`, `git ls-tree`, `shasum -a 256` and isolated `python3 -I -B -W error` checks. The immediate input and prior proof have identical FieldMatch tree `984ac71cdb6e8149b31dba07e664189d06bf91f4`. All eight changes from the immediate input are within FieldMatch. The official tree stays `cb9736185f27eefcd9fc8dec48b1d7fdd3327de0`. Only the manifest digest changed in the driver.

All 328 modules are reachable from `ReflectedGap` through 405 internal import edges. The 1,060 requested reports add thirteen in four new modules and two in WilsonReflection to the prior 1,045. All six changed Lean files matched the direct inputs. Their 22 recorded reports listed only `propext`, `Classical.choice` and `Quot.sound`. I checked the recorded logs and replay inputs. The author supervises the clean Lean replay separately. I matched 1,265 frozen parent source blobs, regenerated the two aggregate byte strings and checked the recorded 1,267-module, 6,219-report audit. All 918 common Xu pins agree. The additional 429 official modules are outside this graph.

For an exact finite check I took $a\in\{1/8,1/4,1/2,1\}$, $p\in\{1/4,1/2,1\}$, $\delta=p/2$, $m,N\in\{0,1,2\}$, the least admissible $j,q$ and $t=8l\log 2$ for $l=0,1,2,3$. With $D=2$ I checked the normalized inequality at $T=1,2^l,2^{2l}$, $i=0,1,2,4$. All 5,184 cases and 108 reverse exponent identities passed. Replacing $e^{-\delta t}T^k$ by $e^{-\delta t}$ in this comparison of upper and lower bounds failed in 2,592 cases. For every two-by-two matrix $M$ with real and imaginary components from $\{-1,0,1\}$, I compared the first columns of $(zM^\dagger)^\dagger$ and $\overline z M$ for $z=1,\mathrm i,1+\mathrm i$. All 19,683 cases passed. Omitting the outside adjoint failed 18,954 cases and dropping scalar conjugation failed 12,960.

| Evidence | SHA-256 |
|---|---|
| Xu v2 manuscript | 8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66 |
| [Manifest](FieldMatch/Sources.sha256) | 8693e087ea3d161b317ade063702c366d21e9c87c06e6d8fa2fe916a968323eb |
| [Matching driver](FieldMatch/verify_match.py) | f7b9a6cad3eec37f9e172c90a7c1ddaddd6413e578a09f7a5c5aec459a4692f8 |
| Matching inputs | 9c533eb2ad10ffa5f29b95847f2d408578c80cd67ee6e4bb2f5dc01cb459fabb |
| Six direct logs, sorted compact JSON pairs of module and SHA-256 | 1c48786c39d8300852b6c8336fe1affb4711bdcf8b6df952e7e2212cd5cf3466 |

Signed by OpenAI Codex GPT-6 `/root/reflected_audit`, distinct same-family internal AI reviewer under Li Botao, 28 December 2026 UTC.
