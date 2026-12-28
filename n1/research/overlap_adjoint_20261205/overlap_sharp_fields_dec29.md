# A single sharp energy cut for the radial Wilson expansion

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · overlap-adjoint-20261205 · H1.B1–B3 and U1 · 28 December 2026 UTC.
Li Botao, operator. OpenAI Codex GPT-6 /root, author.
[Kai Xu, v2](https://arxiv.org/abs/2612.20720v2), lines 1635–1664 and 2071–2124.
Source SHA-256 `8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66`.
Input `da3f6c28c4a90dfe5f7c58f419816bc693f955b7`, integrated through `7d27a4c6b9be45ddb62d3c19c637beb1919fb2f2`.

## 1. Which estimate suffices

Use the [graded radial products](overlap_radial_fields_dec28.md#1-ordered-boundary-values)
at separation $r=e^{-t}$. Let $P_K$ be the common Hamiltonian's
projection through energy $K$ and $\Omega$ the vacuum. Write
$X(t,K)$ for the two-sided compression of one radial word and
$O_i(K)$ for the analogous blocks of a fixed finite list of local
fields of its parity. Under the physical hypotheses of
[wilson_window_iff](FieldMatch/WilsonReflection.lean) the following
are equivalent.

* For some $a,p>0$ and $C\ge0$, for all sufficiently large $t$,
  at just $K=e^{at}$,
  $$
    \operatorname{dist}\left(X(t,K)\Omega,\,
        \operatorname{span}_{\mathbb C}
            \{O_i(K)\Omega\mid i\ \text{in the fixed list}\}\right)
          \le C e^{-pt}.                                           \tag{1}
  $$
* For some functions $c_i(t)$, rate $\delta>0$ and integer $k\ge0$,
  for all sufficiently large $t$ and all $K\ge1$, the compatible
  residual satisfies
  $$
    R(t,K)=X(t,K)-
       \sum_{\substack{i\\\mathrm{local\ fields}}}c_i(t)O_i(K),
    \qquad
    \|R(t,K)\|\le 2 e^{-\delta t}K^k .                              \tag{2}
  $$

In (2) the weighted residual with $(1+H)^{-k-1}$ on each side,
for Hamiltonian $H$, is recovered as a norm limit along dyadic
cuts. Its norm is at most $2(1+4\cdot 2^k)e^{-\delta t}$, and
every fixed positive cut of the unweighted residual tends to zero.
These are included in [heatControl](FieldMatch/HeatControl.lean).

The list can be empty or linearly dependent. The exponent $a$ is
existential. In (2) take $a=\delta/(k+1)$, multiply by $\|\Omega\|$
and use $-\delta+ak=-a$ to get (1).

Conversely [window_fit](FieldMatch/WindowFit.lean) uses slack
$e^{-pt}$ above the infimum. It picks coefficients at each large
$t$, without measurability or a bound on their size. The vacuum is
in every positive cut. Compressing the chosen fit from the one
band gives the same estimate with $C+1$ for every smaller band.

[window_price](FieldMatch/WindowPrice.lean) obtains a polynomial
operator bound on the residual. It uses the original growth of
$X$, the finite-dimensional **space of subtractions**, locality and
the measured estimate on the same cyclic net. If $N$ is the time
exponent of the original growth bound, multiply by $e^{-(N+1)t}$.
The subtracted part has vanishing rescaled vacuum columns on every
fixed band, by the triangle inequality. The injective readings of
[short_readings](FieldMatch/ShortSpan.lean) then bound its
coordinates in a fixed basis. This argument controls the represented
subtraction, even with redundant labels.

Write the resulting growth bound as $B e^{N't}K^m$ with integer
$m\ge0$. For any integer $j>(N'+p)/a$, on $K\ge e^{at}$ and $t\ge0$,
$$
    e^{N't}\le e^{-pt}K^j,\qquad
    \|R(t,K)\Omega\|\le B\|\Omega\| e^{-pt}K^{m+j}.
$$
Combining the ranges gives [window_weighted](FieldMatch/WindowPower.lean).
In [window_control](FieldMatch/WindowLift.lean) take $0<\delta<p$
and increase $k$ past both $m+j$ and $m+4(N'+\delta)$.
At a violating selected cut $T$, with $l$ a nonnegative integer,
$$
   \frac{\|R(t,(1+l)T)\Omega\|}{\|R(t,T)\|}
       \le (C+1+B\|\Omega\|)(1+l)^{m+j}e^{-(p-\delta)t}.
$$
The adjoint of the normalized adjoint returns the column in this
numerator. Its decay contradicts the [locality and cyclicity
estimate](FieldMatch/HeatLift.lean) on the rescaled net.
This proves (2).

## 2. The reflected test and the common fields

The previous [reflected test](FieldMatch/WilsonRegular.lean)
also suffices. Its distance uses $e^{-e^{-t/2}H}$ on both the
word and the local columns, with $H$ the Hamiltonian, on all
sufficiently large integer cuts at each large $t$. Decreasing
kernels on the finite coefficient space stabilize. After removing
the common kernel, one fixed reading bounds all later fits, and
compactness produces one fit for all cuts with the slack above.
The inverse heat factor through $e^{t/2}$ costs at most $e$.
This proves (1) at $a=1/2$ under that hypothesis. There is no
claim that (1) at an arbitrary $a$ gives Xu's specified heat rate.

To recover locally integrable coefficients,
[wilson_regularize](FieldMatch/WilsonRegular.lean) projects the
weighted operator itself onto the finite span by a continuous
linear projection. If the projection is $P$, the error is bounded
by $\|1-P\|$ times the previous error. This removes dependence on
the regularity of the choices from the infimum. It supplies
coefficients in the operator expansion. Equality to an independently
prescribed Euclidean coefficient list would need its own comparison.

At each direction the actual inputs are (1) on the two basis
spinors of the odd word and the one indicated even word. The
[spinor reconstruction](FieldMatch/WilsonRepresent.lean) and
[simultaneous readings](FieldMatch/ReflectedReading.lean)
use one sufficiently high energy weight for both finite probe
lists. The resulting [gap implication](FieldMatch/ReflectedGap.lean)
keeps the common spectral measure and Hamiltonian. Its conclusion
includes a one-dimensional vacuum projection through a positive
energy $d$ and $p_0^2-\|\mathbf p\|^2\ge d^2$ on every nonzero
point $(p_0,\mathbf p)$ of the joint spectral support.

The estimates (1) for the physical products, the continuum sector,
matched currents, local modes, angular data and remaining hypotheses
of [reflected_arc](FieldMatch/ReflectedArc.lean) are inputs. This
proof does not produce that sector or establish an unconditional gap.


## 3. Replay and scope

I ran [verify_match.py](FieldMatch/verify_match.py) at Lean 4.19.0
6caaee842e94 with `--trust=0` and two jobs on the previously
[rebuilt union](overlap_reflected_fields_dec28.md#6-reproduction).
See the [source replay procedure](overlap_angular_fields_dec28.md#reproduction).
The extension rows are successive versions of one proof.

| Revision | Modules | Reports | Inputs SHA-256 | Audit SHA-256 |
|---|---:|---:|---|---|
| Union | 1,267 | 6,219 | 9ffe194a6945ec11639c35298f9eae103f8d6d7d9083fcb3dcb373d63b6069e0 | 45fab8b1b1f62dea831e3387c660b10059b86a992b8bfa1b36474a04cbb44bcf |
| [Reflected](reflected_fields_review_dec28.md) `f6c1889b` | 319 | 1,031 | 139d6fe5f65cc5105d4c86ae16b15a5490fe3c92b008c74ada869cfeefdf75fa | ecb873b6deee50ef7e422dad0b40c05519a7643f80379734161fad45bee2abe8 |
| [Distance](distance_fields_review_dec29.md) `b13d79d1` | 324 | 1,045 | e3bbe4c2d801abd8a502f02dac2c5e4209881d016d121e1831ecdd4a49424c92 | 772b6864de054f6970a3a755212b85e3f112eaf7179a17702ee893f9093429dd |
| [Single cut](window_fields_review_dec29.md) `f1cf7141` | 328 | 1,060 | 9c533eb2ad10ffa5f29b95847f2d408578c80cd67ee6e4bb2f5dc01cb459fabb | c87db7fac10e29e4ea74673f921426a2c67de4f6b44aae79f17f50c6b13a9077 |

The final dependency report for `XuGap.EnergyUnits.gap_of_reflected_fields`
contains only `propext`, `Classical.choice` and `Quot.sound`.
The linked reviews are by a distinct internal AI reviewer on
the indicated revisions. No score change.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
