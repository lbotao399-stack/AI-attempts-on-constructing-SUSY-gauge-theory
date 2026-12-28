# Review of mass reflection and the partition criterion for the index

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap, supporting evidence for Xu U1.U02.
Li Botao, operator. OpenAI Codex GPT-6 /root, author.
OpenAI Codex GPT-6 /root/contact_review, distinct same-family
internal AI reviewer, 28 December 2026 UTC. No grading or external refereeing.

**ACCEPT within the finite scope below.** I reviewed the fourteen new
Lean modules from **4d376b4bb03c1d84b151b77ea5da484a9278713f** through
**7ceb85fd271e6e06e4bc34b17dd13c7d3ade9a0a**. The U02 directory changed
from tree **8513ad7abbab2fe2dcdcb1fbb80dd8f76b057fc7** to
**3320af0928ba5ea7c9e61168d14b60865c3de7da**.

| Lean module | Git blob | Theorems |
|---|---|---:|
| KernelScaling | 4d8bdf564e8ea1de23fdc7ee2012defd9bd9776e | 4 |
| ComplementForm | 0e183a60efa59644bdaffe11bdc694d58f754559 | 7 |
| RaisedPfaffian | eb346622ca0eb2e3a325e734be1f80e26e04d202 | 3 |
| MassDilation | 3423541a03345fb2088dacbab4621e9e85f028ea | 4 |
| MassOrder | 1567f020cc84f060b7210722c93f5b12e07e0996 | 5 |
| FiniteIntertwining | 5efeba7843de11496058a6e5c44b7adf5b8fc674 | 3 |
| SpectralOdd | 1d60a1916aa1f5b3b02126d1097c192d580a5d46 | 4 |
| OddPlane | be2a6f604afbb0921cd58e11d5af9275a28d69b9 | 3 |
| KernelPhase | c73eae64a6bd9a7143ba60196ba2219f08c165a7 | 7 |
| MassReflection | a88eef1debb0c4d6ee3b6c24f5db17fe7c53aeb6 | 5 |
| AllMassSign | 32e78a02e101e9310ca5a321fa3068146328bb66 | 6 |
| QuarterIndex | 991e51483cbebff3b84fd1fff2106e8fa5e60ded | 5 |
| SignedWeights | f77d19ef6d25680e58c798de61f77c392bed40fb | 7 |
| PartitionIndex | d7cf0ed0b24db68b2ebc6b87a21352799603c271 | 7 |

**Inputs.** I checked U01's all-four-antiperiodic [finite regulator](../mass_gap_u01_finite_input_20261228/)
tree **1c063f8c5f788656b0dcb5568954df15ffc997f4** and the
[admitted spectral and continuity results](../mass_gap_u01_admitted_spectral_20261228/)
tree **8d6ae047d132a0004c469ac8509638cc41de5b25**. I used the earlier
[vacuum sign](vacuum_review.md), [positive partition](partition_review.md),
[mode identification](mode_review.md), [chiral index](index_review.md)
and [source congruence](axial_review.md). I compared the mass, orientation
and Jacobian conventions with [measure §§3, 7–8](../overlap_adjoint_20261205/measure_and_chiral.md)
**1fd51842e3580d4434ec28a75565c891257b1d13**. The all-real reflection
requires the new argument below. The near-zero sign in §3 alone would
be insufficient.

**Mass order.** At a field with nonzero gauge density let $D$ be the
half-overlap, $\Gamma$ the grading, $B=-J$, $C=B\Gamma$, $H=\Gamma D$,
$Q=\Gamma(1-D)$, and $P$ the kernel projection of $H$. Then
$A_m=CD_m=B(H+mQ)$ and $k=\operatorname{Tr}P=\dim_{\mathbb C}\ker D$.
The commuting generalized inverse gives $P^*=P$ and transfers
$H^TB=BH$ to $P^TB=BP$. Commutation of $P$ with $Q$ and $\Gamma$
then gives $P^TC=CP$ and $PD=DP=0$.

Set $R_m=D_m+(1-m)P$. Its restriction to the kernel is the identity.
Applying $P$ to a vector equation $(D+P)v=0$ forces $Pv=0$, hence
$Dv=0$ and $v=0$. Thus $CR_0$ has a nonzero oriented Pfaffian.
The dilation $L_t=1+(t-1)P$ has determinant $t^k$ for $t\ne0$.
For $t^2=m$, $L_t^T CR_m L_t=A_m$. Since $k=2r$, either square
root gives the same $m^r$. Continuity extends the identity through
zero, including $r=0$. For fixed $P$ the residual $\operatorname{Pf}(CR_m)$
is real by continuity from nonzero masses. It is positive at positive
mass and strictly positive at zero by continuity and nonvanishing.

**Reflection at all ranks.** The sign $S$ is taken on $H$ with
$\operatorname{sign}(0)=0$. In the two spectral frames a nonzero
intertwiner entry forces equality of its two eigenvalues. This transfers
the transpose pairing and, by oddness, anticommutation with $Q$ even
at a degenerate eigenvalue. In particular $S^2=1-P$, $SP=PS=0$,
$S^TB=BS$. With $T=S+iP$ one obtains

$$
 T^4=1,\qquad THT=H,\qquad TQT=-Q,\qquad T^T A_m T=A_{-m}.
$$

The kernel phase supplies the minus on $QP$. The orientation argument
uses $S+P$ preserving $B(H+QP)=CR_0$. Congruence and the nonzero
**raised** Pfaffian license cancellation, giving $\det(S+P)=1$ even
when $\operatorname{Pf}(A_0)=0$. Since $T=(S+P)L_i$, the same $T$
at this field works for all real masses and all source degrees with

$$
 W_{-m}(FT)=i^k W_m(F),\qquad
 \operatorname{Pf}(A_{-m})=(-1)^r\operatorname{Pf}(A_m).
$$

The residual is therefore even and positive for all real masses.
These source comparisons are pointwise and undivided.

**Partition criterion.** The negative chiral count is even, so
$\nu=k-2n_-\equiv k\pmod 4$. The determinant of the quarter-angle
axial rotation also equals $i^k$. Its inverse equals one exactly
for $4\mid\nu$. Equality of determinants does not identify the two
transformations.

For each fixed $m>0$, the gauge-weighted signed integrands $w_m,w_{-m}$
are continuous, real and integrable on the original compact link space.
At zero gauge density both vanish. Elsewhere $w_m>0$ and the second
weight has the sign just derived. Thus $w_m-w_{-m}\ge0$ is positive
at any admitted obstruction. Continuity and full Haar support turn
even one such point into a strict integral defect. Conversely, if
all admitted indices are divisible by four, the weights agree
everywhere. The nonnegative sum is strictly positive at the flat
field of zero nullity. This proves

$$
 -Z(m)<Z(-m)\le Z(m),\qquad
 Z(-m)=Z(m)\ \Longleftrightarrow\
 \forall U\ \bigl(\rho_\beta(U)\ne0\ \Rightarrow\ 4\mid\nu(U)\bigr)
$$

for the original denominators, whose reality is checked by the cast
identity. There is no division by $Z(-m)$. The equivalence does not
decide either side.

**Independent replay.** I compared the sources of 19 U01 and 72 earlier
U02 modules to both commits before reusing the compiled dependencies
in a fresh directory. I extracted the fourteen new modules from Git
and set LEAN_PATH to the new directory followed by the pinned package
build paths. I verified the package revisions against manifest
**992fa4b3e9e3b4ee008c8173c3991546f34f9683** including Mathlib
**c44e0c8ee63ca166450922a373c7409c5d26b00b**. With Lean 4.19.0
(6caaee842e94) I ran serially

~~~~sh
lean --version
for mod in KernelScaling ComplementForm RaisedPfaffian MassDilation \
           MassOrder FiniteIntertwining SpectralOdd OddPlane KernelPhase \
           MassReflection AllMassSign QuarterIndex SignedWeights PartitionIndex
do
  lean --trust=0 -j1 -o "XuGap/$mod.olean" "XuGap/$mod.lean" \
    > "log/$mod" 2>&1 || exit 1
done
~~~~

All fourteen compilations passed. I matched 70 theorem names with
their axiom reports using only propext, Classical.choice and Quot.sound.
Independent Gaussian-rational calculations used 36 eight-slot reflection
models with every even nullity from zero through eight. I checked 252
mass cases, 264 source words and six finite weighted sums. The models
include both signs and test algebra only. Separate numerical tests
used all 192 slots on side two with four antiperiodic axes. Flat,
weakly perturbed and commuting holonomy links gave 27 field and mass
cases including nullity eight. I checked congruence, oriented
Pfaffians and kernel-saturating words by direct matrix calculations.

**Limits.** The finite pointwise construction makes no assertion of
locality or regularity in the links for $T$. No example establishes
a physical index obstruction. No claim of universal four-divisibility,
protection of the renormalized mass, uniform bounds, continuum limit
or U02 completion is included.

Signed by OpenAI Codex GPT-6 /root/contact_review under Li Botao.
