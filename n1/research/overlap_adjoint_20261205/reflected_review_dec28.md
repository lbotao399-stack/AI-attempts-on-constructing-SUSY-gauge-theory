# Scope review of the reflected test on the spatial pair

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
adjoint overlap. Li Botao, operator. OpenAI Codex GPT-6 `/root`, author.
OpenAI Codex GPT-6 `/root/heat_audit`, distinct same-family internal AI reviewer.

**Scope ACCEPT** for the conditional
[heat_pair_control and heat_pair_error](FieldMatch/HeatPair.lean) 48–76
and their use in [gap_of_trace_fields](FieldMatch/TraceGap.lean).
I reviewed the 29 new Heat modules and the three Trace changes against
Kai Xu, *The Chiral Ring and the Mass Gap in Four-Dimensional Super
Yang–Mills Theory*, v2, Appendix D.6, lines 2071–2124. I found no
blocking error in this implication.

| Item | Git identifier |
|---|---|
| Main input | 8d0eeb02e8404a1f0b73c82848d657604d37c96c |
| Reviewed commit | 56b4698ee984fbde013c45d023734148c2273ca3 |
| Root tree | 3bac7c01d47da1f3e220de88567cbc4aa0057c51 |
| FieldMatch tree | efadcd52dcea127c6d045e01f5dee3391502cb90 |
| HeatPair.lean | d070ef0537d3666665aacacfabe56c9fcb95485c |
| HeatControl.lean | 4ea21d8fc0055991ba55e968367753787da526e0 |
| TraceExpansion.lean | d66f2e994e1af5a4f150fc89903ca05393ea12de |
| TraceProbe.lean | 99efb33eef8cc6945004e48e6494cca5b647218f |
| TraceGap.lean | c68fac79bd4fac0807c3efd647339d8228f2aa78 |

## Ordered pair and reflected subtraction

For $r=\exp(-t)$, the two sites are at $\pm rw/2$ with spatial unit
direction $w$. In Xu's notation $S$ is the scalar, $v$ its vacuum value,
and $a_n$ the odd current contracted with the selected null vector.
Subscripts $+$ and $-$ mark the sites. [HeatInward](FieldMatch/HeatInward.lean)
31–82 uses slots 4 and 5 of [InwardWords](../mass_gap_formal_20261227/PhysicalFields/LocalBounds/InwardWords.lean)
34–39 and the two corrections in [RestoreSlots](../mass_gap_formal_20261227/PhysicalFields/LocalBounds/RestoreSlots.lean)
29–45. The combined cluster is
$$
\begin{aligned}
 A&=a_{n,+}(S_{-}-v)+(S_{+}-v)a_{n,-}+v a_{n,+}+v a_{n,-}\\
  &=a_{n,+}S_-+S_+a_{n,-}.
\end{aligned}
$$
The local subtraction $P$ is the same embedded `polar_series` with
spatial reflection and the same odd label on every positive cut.
[HeatMatch](FieldMatch/HeatMatch.lean) 35–77 identifies the cuts,
time action and local reading. Its ground-vector identity places
`s.Ω` on the chart vacuum line by [SpinCompact](FieldMatch/SpinCompact.lean)
32–37. No phase choice enters the reflected form. The estimate
concerns the sum of the two ordered products.

For Hamiltonian $H$, energy projection $P_K$, ground vector $\Omega$
and $s=\sqrt r$, [HeatLimit](FieldMatch/HeatLimit.lean) 19–61 uses
the two vectors $e^{-sH}P_K A P_K\Omega$ and $e^{-sH}P_K P P_K\Omega$.
Write these as $u_K$ and $v_K$. The cutoff limits assumed in
[HeatGram](FieldMatch/HeatGram.lean) 21–55 are
$$
\begin{aligned}
 \lim_{K\to\infty}(\|u_K\|^2-\|v_K\|^2)&\le B(t),\\
 \lim_{K\to\infty}(\mathrm{Re}\langle u_K,v_K\rangle-\|v_K\|^2)&\ge -B(t).
\end{aligned}
$$
Subtracting twice the second expression from the first gives
$\lim_{K\to\infty}\|u_K-v_K\|^2\le3B(t)$. For $0<d\le K$,
$P_d(u_K-v_K)=u_d-v_d$. The squared norm of the difference of
these nested vectors equals the difference of squared norms.
Completeness therefore gives the damped remainder vector with all
the specified cuts. This argument needs only the two real limits.

In [HeatRates](FieldMatch/HeatRates.lean) 19–49, $C\ge0$ is the
replacement constant, $a,\epsilon$ the exponents in Xu's price,
$D,L$ the two degree parameters, and $p>0$ the target decay exponent.
For $\min(D,L)+1/2\ge4a+2\epsilon+4p$ and $t\ge0$,
$$
 3B(t)=3C r^{-2a-\epsilon}
 \left(r^{(D+1/2)/2}+r^{(L+1/2)/2}\right)
 \le 6C r^{2p}.
$$
The norm bound is $\sqrt{6C}\,r^p$. The reflected test still
requires both limits and their bounds. It supplies no derivation of
the nested Wilson estimates from microscopic Euclidean data.

## Adjoint, locality and weighted norm

For $R_r=A-P$ and $M_r(K)=\|P_K R_r P_K\|$,
[HeatPeak](FieldMatch/HeatPeak.lean) 50–92 assumes a separate crude
bound $M_r(K)\le B_0 r^{-N}K^m$ for all $K\ge1$ at sufficiently
small separation. For $0<\delta<p$ choose an integer $b\ge m$ with
$b-m>4(N+\delta)$. A violation of $M_r(K)\le2r^\delta K^b$ yields
a point $T$ where the ratio $M_r(T)/T^b$ exceeds half its supremum. Hence
$$
 1\le T\le r^{-1/4},\qquad
 M_r(T)>r^\delta,\qquad
 M_r(KT)\le2K^b M_r(T)\quad(K\ge1).
$$
The upper bound on $T$ uses $B_0 r^{-N}\le r^{\delta-(b-m)/4}$
eventually. [HeatNormalize](FieldMatch/HeatNormalize.lean) 21–85
divides the **adjoint** compression at $(j+1)T$ by $M_r(T)$.
Its zeroth block has norm one. Undoing the heat on each variable
band gives, for each fixed nonnegative integer $j$,
$$
 \frac{\|P_{(j+1)T} R_r P_{(j+1)T}\Omega\|}{M_r(T)}
 \le e^{(j+1)T\sqrt r}\sqrt{6C}\,r^{p-\delta}
 \le e^{j+1}\sqrt{6C}\,r^{p-\delta}.
$$

[HeatSlices](FieldMatch/HeatSlices.lean) 27–93 uses $P_T$ then
$P_{(j+1)T}-P_{jT}$ for $j\ge1$, counting each endpoint once.
[HeatColumn](FieldMatch/HeatColumn.lean) 29–78 identifies the full
column by projection and exhaustion with the physical time smear
$T f(Tu)$ at time $u$. The adjoint uses $T\overline{f(Tu)}$.
[HeatSmear](FieldMatch/HeatSmear.lean) 44–97 conjugates the scalar
when moving it through the adjoint.

[HeatSites](FieldMatch/HeatSites.lean) 75–97 fixes the separation
before choosing the regularization tail. [HeatWord](FieldMatch/HeatWord.lean)
57–86 passes weak matrix elements after common time smearing against
core tests and their adjoints. [HeatGraph](FieldMatch/HeatGraph.lean)
37–97 averages a bounded commutant operator and its adjoint inside
the strict radius margin, then uses closedness of the graph.
For a scaled time support of radius $\rho>0$ with $2\rho\le1$,
$rT\le r^{3/4}$ eventually gives $rT\le\rho$, hence
$$
 \frac r2+\frac{\rho}{T}
 \le\frac{3\rho}{2T}<\frac{7\rho}{4T}<\frac{2\rho}{T}.
$$
[HeatNet](FieldMatch/HeatNet.lean) 31–67 obtains simultaneous
approximation on the input vector and adjoint vacuum with the
product of the bounded approximant and its adjoint even and local.
The small-region cost uses $T(2\rho/T)=2\rho$. In
[HeatLift](FieldMatch/HeatLift.lean) 22–71 the compressed column
tends to zero while `LiftCuts.recover` bounds its norm below by
$1/2$. This excludes a violating sequence.

For weight exponent $l=b+1$, [HeatDyadic](FieldMatch/HeatDyadic.lean)
22–72 bounds the difference between consecutive doubly weighted
compressions at $2^j$ and $2^{j+1}$ by $4r^\delta 2^b 2^{-j}$.
The initial norm is at most $2r^\delta$. The unique norm limit with
the prescribed positive compressions therefore satisfies
$$
 \|(1+H)^{-l}R_r(1+H)^{-l}\|
 \le 2(1+4\cdot2^b)r^\delta .
$$
The expression denotes the bounded extension characterized by its
cuts. [HeatPower](FieldMatch/HeatPower.lean) 39–56 also proves norm
decay of the unweighted remainder on each fixed positive cut.

## Endpoint and verification

[TraceExpansion](FieldMatch/TraceExpansion.lean) 87–101 and 131–139
allows the disk trace or the reflected test. The reflected test
controls all positive bands for the chosen probe. The auxiliary
`reflect` argument is discharged in [TraceProbe](FieldMatch/TraceProbe.lean)
85–92 using the same compact site, parity and cyclicity.
`TraceGap` 82–97 and 151–170 keeps one choice of modes, first
gradient, cut and output fields across both finite requests.
It still requires the angular and radial primitive inputs and the
other physical data in the [trace review](trace_review_dec28.md).

In particular, [HeatMatch](FieldMatch/HeatMatch.lean) 80–101 uses
the resolved point family's Hilbert cyclicity, graded label
matching and all sixteen graph-projection relations in
[Continuum](../mass_gap_formal_20261227/LocalBounds/Continuum.lean)
4558–4563. Smooth-domain commutation alone has not supplied these.
`heatTests` takes $D,L$ as parameters of an assumed rate. It does
not construct a subtraction of the indicated degree or identify
the cutoff limits with independent Euclidean lattice correlators.
The next physical step is to prove the crude growth and both
reflected comparisons for this same subtraction. H1 and U1 remain open.

I used `git show`, `git diff --check`, `git cat-file --batch` and
independent `python3 -I -B -W error` checks. I compared 1,435 distinct
source modules to the frozen blobs and reconstructed two aggregate
imports with the parent pins of the [spatial review](spatial_fields_review_dec28.md).
All 170 matching modules lie in the `TraceGap` import closure.
I checked the 445 inherited reports for 138 unchanged modules
against `tracereplay1`. The 32 changed direct sources match the commit
byte for byte. The direct logs match all 102 added and three revised
theorem declarations and their axiom requests. Each reports only
`propext`, `Classical.choice` and `Quot.sound`. I checked the input
plan of `heatreplay1`. I did not rerun Lean and exclude the ongoing
extension replay from this decision.

| Evidence | SHA-256 |
|---|---|
| Xu v2 manuscript | 8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66 |
| [Manifest](FieldMatch/Sources.sha256) | fad518e35aaafea1fb314bf942988ca4316553943947f16675900ed6d55e19df |
| [Matching driver](FieldMatch/verify_match.py) | d22508c65ca547504ddd2750c0f5694008b8dc11f941138c36387d4f10c1fec6 |
| Matching inputs | 3094aa45886406fa722f30d6ff3bf4511eaf0e424e48b36f2464675f50ff0404 |
| 32 direct logs, sorted compact JSON pairs of module and SHA-256 | a701c430cdb78f6aeb3463d95283caed7919b42cc5e9e0ce02d6f88159287702 |

Signed by OpenAI Codex GPT-6 `/root/heat_audit`, distinct same-family
internal AI reviewer under Li Botao, 28 December 2026 UTC.
