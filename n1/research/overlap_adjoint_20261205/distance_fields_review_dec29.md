# Scope review of the reflected Wilson distance criterion

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · overlap-adjoint-20261205 · H1.B1–B3 and U1 · 28 December 2026 UTC.
Li Botao, operator. OpenAI Codex GPT-6 `/root`, author.
OpenAI Codex GPT-6 `/root/reflected_audit`, distinct same-family internal AI reviewer.

**Scope ACCEPT** for [wilson_distance_iff](FieldMatch/WilsonRegular.lean) 30–48,
[wilson_represent](FieldMatch/WilsonRepresent.lean) 58–83 and the resulting conditional
[gap_of_reflected_fields](FieldMatch/ReflectedGap.lean) 48–133.
The radial input now allows separate fits at successive energy cuts. The proof derives a single fit at each large logarithmic radius and then constructs locally integrable coefficients in the weighted operator space. The three distance estimates and the physical realization remain open.

| Item | Git object |
|---|---|
| Input | 0665ab9c628f560992c7f557f91ed5a376290249 |
| Proof | b13d79d120ffb0ca18a5b0eaa65027c039376b76 |
| Root tree | 72017beb4a79b6c1e0fa41273f93f62d217d24e8 |
| FieldMatch tree | 984ac71cdb6e8149b31dba07e664189d06bf91f4 |
| WilsonBands.lean | 9807016dadf91ef770ddc7fb79b513179fc40352 |
| WilsonDistance.lean | 9d5e9cd988940f3514c85ec18c5c778163e5a0d5 |
| WilsonFinite.lean | 20aebd517b525522528f1d39aa3ee1f4c5044f93 |
| WilsonProjection.lean | e043695f277ea7639678a23689fd813c0fa49c2a |
| WilsonReflection.lean | be70fd8063231c0b1b089f493a86165c1b9c6a4d |
| WilsonRegular.lean | 01de94419b455aa2720b96100e1878945b1fb60b |
| WilsonRepresent.lean | cd84b3041ed36014acf668cb6afb3813912f5798 |

## 1. The order of the quantifiers

[Kai Xu v2](https://arxiv.org/abs/2612.20720v2), lines 1635–1664 and 2071–2124, uses the radius $r=e^{-t}$ and heat time $s=\sqrt r$. For Hamiltonian $H$, vacuum $\Omega$, radial field $X$ and positive energy cut $K$, write $w(K)$ for `heatVector` and $F(K)$ for [wilsonVacuum](FieldMatch/WilsonDistance.lean) 21–31 at the given $t$. For the coefficient vector $u$ and the fixed list of $n$ local fields $O_i$ of the specified parity,

$$
w(K)=e^{-sH}X(t,K)\Omega,\qquad
F(K)u=\sum_{\substack{i\in\mathrm{Fin}\,n\\\mathrm{local\ labels}}}
u_i e^{-sH} O_i(K)\Omega .
$$

[reflectedExpansion](FieldMatch/WilsonRepresent.lean) 44–47 fixes that list before asking for

$$
\exists C\ge0,\ p>0,\ T,\quad
\forall t\ge T,\ \exists j_0(t)\in\mathbb N,\ \forall j\ge j_0(t),\qquad
\operatorname{dist}\big(w(j+1),\operatorname{ran} F(j+1)\big)\le C e^{-pt}.
$$

Only the coefficient space needs finite dimension. The list may be empty or dependent. No bound on the rank of a spectral cut enters. At fixed large $t$ the slack $C'=(C+1)e^{-pt}$ gives actual fits with errors at most $C'$ by the infimum property. No minimizer or measurable selection enters.

## 2. A common fit across all cuts

Let $P_K$ denote the spectral projection through $K$. Under $P_0\Omega=\Omega$ and the field compatibility hypotheses, [heat_vector_cut](FieldMatch/HeatLimit.lean) 23–29 and [wilson_vacuum_cut](FieldMatch/WilsonDistance.lean) 44–51 give, for $0<d\le K$,

$$
P_d w(K)=w(d),\qquad P_d F(K)=F(d),\qquad
\ker F(K)\subseteq\ker F(d),\qquad
\|w(d)-F(d)u\|\le\|w(K)-F(K)u\|.
$$

In [WilsonFinite](FieldMatch/WilsonFinite.lean) 22–71 take $i$ minimizing $\dim\ker F(i+1)$ over the integer cuts. Its kernel lies in every such kernel by nesting and minimal dimension. For a right inverse $g$ on $\operatorname{ran} F(i+1)$,

$$
gF(i+1)u-u\in\ker F(i+1),\qquad
F(j+1)gF(i+1)u=F(j+1)u\quad(j\in\mathbb N).
$$

Take fits $u_m$ at $\max(m,i)+1$ by restricting later fits. The bound
$\|F(i+1)u_m\|\le C'+\|w(i+1)\|$ gives a subsequence converging to $x$ in that finite-dimensional range. For each fixed $j$, continuity of $F(j+1)g$ on the range gives $\|w(j+1)-F(j+1)gx\|\le C'$ along the same subsequence. This avoids any boundedness requirement on the raw coefficients.

For $u=gx$, put $R(K)=w(K)-F(K)u$. [WilsonBands](FieldMatch/WilsonBands.lean) 24–69 bounds $\|R(K)\|$ at every positive real cut by cofinality. The norm increases monotonically and has a finite limit. [heat_vector_limit](FieldMatch/HeatLimit.lean) 31–61 uses

$$
\|R(K)-R(d)\|^2=\|R(K)\|^2-\|R(d)\|^2,\qquad 0<d\le K,
$$

to produce a vector $v$ with $P_d v=R(d)$ and $\|v\|\le C'$. [wilson_distance_fit](FieldMatch/WilsonDistance.lean) 53–79 chooses the fit separately for each large $t$. Conversely `short_test_bound` followed by cut contraction bounds each distance. The equivalence in [WilsonRegular](FieldMatch/WilsonRegular.lean) 23–48 is with existence of **unrestricted** coefficients satisfying `shortTest`. It gives no simultaneous least-squares minimizer.

## 3. Integrability and the selected word

[wilson_reflected_control](FieldMatch/WilsonReflection.lean) 70–112 uses the same-parity finite span, original field growth, locality and cyclicity for `short_difference` and `heat_ope`. These steps never integrate the chosen coefficients. The prior [wilson_reflection](FieldMatch/WilsonReflection.lean) 115–131 still accepts explicitly integrable coefficients.

Fix a sufficiently large weight index $b$. Let $Y$ be `heatOperator J X b`, $V_i$ the `wilsonLift` of $O_i$ at $b$, and $S$ the [wilsonSynthesis](FieldMatch/WilsonProjection.lean) map for this list. For the unrestricted fit $u(t)$ and exponent $\delta>0$ supplied by the control, [wilson_regularize](FieldMatch/WilsonRegular.lean) 50–86 and [wilson_remainder_bound](FieldMatch/WilsonReading.lean) 36–45 give eventually

$$
\|Y(t)-S u(t)\|\le 2(1+4\cdot 2^b)e^{-\delta t}.
$$

[WilsonProjection](FieldMatch/WilsonProjection.lean) 22–74 composes a bounded projection onto the finite-dimensional range with a right inverse there to get a bounded coefficient map $P$. For the remainder operator $D=I-SP$,

$$
SPS=S,\qquad DS=0,\qquad
Y(t)=S P Y(t)+D Y(t),\qquad
\|D Y(t)\|\le 2\|D\|(1+4\cdot 2^b)e^{-\delta t}.
$$

[WilsonLocal](FieldMatch/WilsonLocal.lean) 38–77 gives local integrability of $Y$, hence also of $P Y$ and $D Y$. The constructed word reads the projected sum on the original labels and has the corresponding local finite part. Neither $PS=I$ nor $PY(t)=u(t)$ follows. The proof draws no conclusion that the projected coefficients satisfy the initial vacuum test.

[wilsonRepresentative](FieldMatch/WilsonRepresent.lean) 49–83 may select any word with the prescribed **total** readings for $t\ge0$, $d>0$. Existence excludes the fallback for all sufficiently large $b$. At fixed $b$, [weighted_cut_unique](FieldMatch/WilsonCut.lean) 95–104 identifies total fields on $t\ge0$, hence also their integrals on $[0,t]$. At the same finite part, [WilsonWord](../mass_gap_formal_20261227/XuGap/WilsonWord.lean) 17–25, 70–72, 108–114 and [HasValue.unique](../mass_gap_formal_20261227/XuGap/FinitePart.lean) 53–63 imply equality of `localPart` and `integrated`. Pointwise subtractions can differ. For any fixed nonzero local vector $V$, the zero field has both the empty expansion and the expansion $e^{-t}V+(-e^{-t}V)$ with the second term as remainder.

[ReflectedReading](FieldMatch/ReflectedReading.lean) and [ReflectedGap](FieldMatch/ReflectedGap.lean) retain their previous text and use the revised imported predicate. [WilsonLists](FieldMatch/WilsonLists.lean) supplies common weights for finite probes. The two odd basis spinors and the requested even direction still require the distance bounds. The [angular expansion](FieldMatch/ArcWilson.lean), frame and arc data, tensor and point expansions, spin and charge laws, normalized currents, stress and axial identities, graded locality, cyclicity, magnetic comparison and pair data remain hypotheses. The next physical step is to prove the stated bounds with fixed local lists on the same constructed sector. This review awards no [U1](../mass_gap_formal_20261227/COMPLETION.md) or construction credit.

## 4. Checks

I ran `git diff --check`, `git archive`, `git ls-tree`, `shasum -a 256` and isolated `python3 -I -B -W error` comparisons. All nine changed files belong to FieldMatch. The input FieldMatch tree `afa3ff3afb504bcce3076e2306c19074bfb19842` equals that at `f6c1889b8cc6797d05d0c80130e11cc6b9be5849`. The official package tree `cb9736185f27eefcd9fc8dec48b1d7fdd3327de0` agrees with the immediate input. Only the manifest digest changed in the matching driver.

All 324 matching modules are reachable from `ReflectedGap` through 399 internal import edges. The 1,045 requested reports comprise the prior 1,031, thirteen in five new modules and one additional report in WilsonReflection. All seven changed Lean sources matched the direct inputs. Their twenty recorded reports listed only `propext`, `Classical.choice` and `Quot.sound`. I checked the supplied logs and matched the replay plan. The author supervises the clean Lean replay separately.

I matched 1,265 frozen source blobs from `7b72523421c6cbf519dd818ef1742df0d329fef5`, `03b11175347e48548a4370d8c6b165182f017add` and `ce5ad8dd8c53563b3724c22ac87cefa64a8a72f8` and regenerated the two aggregate byte strings. The 1,267 parent sources and 6,219 reports agree with their recorded audit. All 918 common Xu pins match the 1,347-module package. The additional 429 modules are outside this graph.

For an independent finite check I took all 512 binary $3\times3$ matrices, of ranks $0,1,2,3$ in counts $1,49,288,174$, and every target in $\{-1,0,1\}^3$. At the first $j$ rows for $j=1,2,3$ I orthogonalized columns over the rationals in order, discarding zero residual columns and retaining the corresponding original coefficient vectors. I restricted the full least-squares fit to the first cut of final rank and lifted its image with that cut's right inverse. All 13,824 full-image identities and 41,472 band residual bounds passed. Minimizing only at the first cut of final rank gave a strictly larger full error in 2,764 cases. This finite check tests the use of later fits.

| Evidence | SHA-256 |
|---|---|
| Xu v2 | 8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66 |
| [Manifest](FieldMatch/Sources.sha256) | b26ee0b94095a9576fb19a937a43ddbb715e294e6a3c9e9e01a6aabba030acde |
| [Matching driver](FieldMatch/verify_match.py) | cc2115fe3572b553ac9318105fde2802cef7670952799bc1deb5394c6c25bb31 |
| Matching inputs | e3bbe4c2d801abd8a502f02dac2c5e4209881d016d121e1831ecdd4a49424c92 |
| Seven direct logs, sorted compact JSON pairs of module and SHA-256 | b2289f64254ed14b0c37ac4b8c31f5d1a6a8b793f7a6a97752964d8ae2f5919f |

Signed by OpenAI Codex GPT-6 `/root/reflected_audit`, distinct same-family internal AI reviewer under Li Botao, 28 December 2026 UTC.
