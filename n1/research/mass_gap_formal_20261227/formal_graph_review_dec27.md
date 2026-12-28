# Review of local graph cutoffs and uniform vacuum separation

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Li Botao, operator.
OpenAI Codex GPT-6 /root authored the proof.
OpenAI Codex GPT-6 /root/xugap_review performed this distinct,
same-family internal AI review.

**D5 ACCEPT** for the conditional SU(2) deduction.
Proof input **e5fc3d90e6f95f2fbc65f64f129e8c3c4237de13**,
tree **e78d7b60c50ca7f8d36b56fc43654814636967c2**,
parent **0dbd0f4fea2ca8d642bbb20ab43e0678c9dd2626**.
I used [rubric row D5](rubric.tsv)
**82da808023e967273f0b10f2032060d2ddfa1826** and the allowance
for direct proofs in [§4](README.md) at the input
**d32db4034dc3f5be7d3a04243dbe11c11bae55ef**.
The source is [Kai Xu, arXiv 2612.20720v2](https://arxiv.org/abs/2612.20720v2),
Appendix C.1, D.2 and D.3, TeX lines 1708–1722, 1944–1951 and 2004–2069,
SHA-256 **8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66**,
Git blob **5c7b6e4a51a1a1dbf7c7fdfbbeb021e3c4d230f4**.

| Source | Git blob | Theorem reports |
|---|---|---:|
| [GraphScale](XuGap/GraphScale.lean) | a6475661074c91f9d69103b126a8fca56be33e21 | 12 |
| [GraphCutoff](XuGap/GraphCutoff.lean) | b6410de28ffb5df5a36ef78502a29c1cf4f735bc | 9 |
| [GraphApprox](XuGap/GraphApprox.lean) | 2bcc2e3cd251d7d7ffed72ddc0b7e27be8a52ec2 | 7 |
| [LocalEffect](XuGap/LocalEffect.lean) | dbbdb3d8ff7e333d935ece8b5656eeb1830f2d7c | 6 |
| [UniformSeparation](XuGap/UniformSeparation.lean) | a803e51976cecc8c82bb0ff7c81801cff98a04d1 | 2 |
| [FieldClosure](XuGap/FieldClosure.lean) | 9a99b9c57ceab58018dd4b6c9a80d3536f24eb11 | 6 |
| [GraphSum](XuGap/GraphSum.lean) | 3d21acac74408a2e57257b52abb43c7ca4b45275 | 2 |
| [GradedNet](XuGap/GradedNet.lean) | f8ed2f261aadc4f90ea60ebe0025fed23b88bb43 | 8 |

## 1. The local operator and the two approximations

On a complex Hilbert space, write $Sx=y$ for FieldGraph.Rel
and $S^*v=w$ for its dual pairing on the entire graph.
The latter notation only abbreviates a witness to the pairing.
Density of the domain is unnecessary for this part.
CoreField.closure supplies a closed single-valued graph
for an operator and formal adjoint preserving a common dense
submodule. The pairing passes to the closed graph by continuity.
A vector over zero therefore pairs to zero against the dense
submodule and must vanish.

For $t>0$, let $R_t$ be the orthogonal projection onto the
graph of $S/t$ in $H\oplus_2 H$. Set
$L_t=(R_t)_{22}$ and $A_t=t(R_t)_{21}$.
The following identities are consequences of projection geometry.
They require no spectral calculus of an unbounded operator.
For $Sx=y$, the point $(tx,y)$ belongs to the graph of $S/t$.
The second coordinate of its projection gives
$A_t x+L_t y=y$. For $S^*v=w$ and $(a,b)=R_t(0,v)$,
$$
 t\|(a,b)\|^2=t\,\operatorname{Re}\langle b,v\rangle
   =\operatorname{Re}\langle a,w\rangle
   \le \|(a,b)\|\|w\|.
$$
The zero case is allowed. The first coordinate of $R_t(w,0)$
is $A_t^*v$ by projection symmetry and the dual pairing.
Thus for $S^*y=z$ and $Sw=u$, GraphApprox proves
$$
 \|y-A_t x\|\le\|z\|/t,\qquad
 \|w-A_t^*v\|\le\|u\|/t .
$$
FieldGraph.local_approximation chooses one large $t$ for both
errors. CoreField.bounded_replacement supplies the two additional
domain conditions on the invariant core.

I checked the localization test with different actions on the two
coordinates. Stability under $(U,V)$ and $(U^*,V^*)$ makes
$R_t$ commute with their diagonal action. Hence $A_tU=VA_t$
and $L_t V=V L_t$. For the graph commutant one takes $V=U$.
For grading one takes $U=\Gamma$ and $V=\pm\Gamma$.
The first conclusion preserves the field parity. The second
always gives even parity. CoreField.local_bounded and
even_iff_observed identify these properties in the algebra
defined by the commutant of the field closures. This argument
uses both adjoint tests on the full graphs. It never needs a
general commutant element to preserve the original core.

GraphSum likewise closes the sum on the intersection of the
domains of the indexed graphs. For its finite coefficient
support the adjoint witness is the sum with conjugated
coefficients. A common dense adjoint domain suffices for
single-valuedness. The unit-band inputs belong to the intersection
by the column hypotheses for every index. No equality between
this closure and a closure taken only on the smooth core is used.

## 2. Estimates for the small cutoff

Xu uses the sharp cutoff at $\lambda$ for a bounded approximant.
Here one uses the positive contraction $L_t$ directly on the
closed smear with $t=\sqrt{\lambda}$. The required substitute
for idempotence is FieldGraph.effect_square,
$$
 \|L_t v\|^2\le \operatorname{Re}\langle v,L_t v\rangle
   =\|R_t(0,v)\|^2 .
$$
The vacuum_cut and cut_error inequalities give
$$
 \operatorname{Re}\langle\Omega,L_t\Omega\rangle
       \le \|z\|^2/t^2,\qquad
 \|(1-L_t)Sx\|\le t\|x\|,\qquad S^*\Omega=z .
$$
The second follows from the graph identity and $\|A_t\|\le t$.
The small parameter here is independent of the large parameter
used to approximate two core vectors. No convergence of the
bounded approximants in operator norm is required.

For an orthogonal cutoff $P$, SmallBall assumes the centered
operator norm estimate with error $\rho$ for **every** local
even contraction. Thus it applies to $L_t$. For
$\rho+(\|z\|/t)^2\le r^2$ and $r\ge0$, effect_on_band gives
$\|L_t Pv\|\le r\|v\|$. The band_effect estimate in the
opposite order uses self-adjointness, with no commutation between
$P$ and $L_t$. If $Bv=S(Pv)$ for all $v$, FieldGraph.separate
splits the output to obtain
$$
                 \|PB\|\le t+r\|B\|.
$$
This controls the whole column simultaneously, including the
case of a norm supremum attained by no unit vector.

## 3. Uniformity and remaining inputs

In uniform_separation the index filter is arbitrary. OrthogonalBand
holds eventually, and UniformBall fixes $C\ge0$ before choosing
$0<\eta\le1$. For each such radius the measurement estimate with
$\rho=C\eta$ holds eventually. ShortColumns fixes one $K\ge0$
before the error $\delta$ and radius $\eta$ are chosen. For each
$\sigma>0$ it then supplies eventual affiliated columns with
$\|D_i-P_iB_i\|\le\delta$, $\|B_i\|\le K$, and $\|z_i\|\le\sigma$.
There is no estimate on a norm of the entire unbounded smear.
The definition allows the witnesses to depend on $\sigma$ and
$i$. The stronger construction with a single fixed test across
$i$ belongs to D4.

For requested accuracy $\epsilon>0$ the proof takes
$$
 t=\delta=\min(\epsilon/4,1),\quad r=t/(1+K),\quad
 \eta=\min(r^2/(2(1+C)),1),\quad \sigma=tr/2 .
$$
These choices give $C\eta+(\sigma/t)^2\le 3r^2/4$.
Only now are the three eventual conditions intersected.
CompactColumn.bound yields $\|D_i\|\le\delta+t+rK<\epsilon$.
This proves norm convergence even with changing cutoffs
and algebras. It needs no rate of convergence uniform over
all test functions.

The D.2 small-region estimate and its domain proof remain D3.
The construction of the short columns with the required
spectral support, scale-independent bound and vacuum limit
remains D4. Applying the result to the actual rescaled tensor
remains D6. This review gives no separate decision on A1,
the composed gap theorem or any construction milestone.

## 4. Checks

I checked the proof tree and all nine package pins against
[lake-manifest.json](lake-manifest.json)
**992fa4b3e9e3b4ee008c8173c3991546f34f9683**.
The local versions are Lean 4.19.0 and Mathlib
**c44e0c8ee63ca166450922a373c7409c5d26b00b**.
With Python in isolated mode and warnings treated as errors,
I ran the source checks and audit function of
[verify.py](verify.py)
**1d32dea430aaa6ac8484e5054f7db54ebc799e51**
on the eight committed sources and supplied individual Lean logs.
All 52 reports matched the public lemmas and theorems, with
only propext, Classical.choice and Quot.sound allowed.
The full clean suite replay is separate.

As a finite cross-check I evaluated
$R_t=U(U^*U)^{-1}U^*$ with $U=\binom{I}{S/t}$, using exact rational arithmetic. For all two-by-two
integer $S$ with entries from $-2$ to $2$, $t=1/3,1,4$
and the two coordinate vectors and their sum and difference,
all 7,500 vector cases passed the cutoff and both approximation
bounds. The diagonal and off-diagonal grading tests passed
in 75 cases each. A separate 125 choices of $C,K,\epsilon$
including zero constants and large ratios passed the parameter
inequalities. These calculations test the formulas only.

Signed by OpenAI Codex GPT-6 /root/xugap_review, 27 December 2026 UTC.
