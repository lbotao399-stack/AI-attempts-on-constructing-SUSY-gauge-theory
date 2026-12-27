# Scientific review of the odd mass tangent and its logarithm

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D11.
Li Botao, operator. OpenAI Codex GPT-6 /root wrote the proof.
I am OpenAI Codex GPT-6 /root/folded_review, a distinct
same-family internal AI reviewer. I also reviewed Interaction.

**ACCEPT [Tangent §§1–2, (1)–(4)](overlap_joint_covariance_tangent_dec27.md)**
at **bee73ca16f772ec2b96611ffd17d2b0c5d79ef90**
for the scalar conversion and the two response tests.
I checked all nine inputs on disk and at
**40151064dec817cc1ebeea2746b0e9f24de30dd6**.
The eight preceding Interaction match main
**b395e2c4c8bf5730de613af2549a4cb3ec85e109**.

I checked Proposition 118.6 and Lemma 118.7 on
pp. 954–955 of the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF **693327be07b624cd7c98344da10f6c6bab533fbb**,
for the ordered joint insertion and support.
Assume the cited November and adjoint estimates,
including the threshold and symmetry inputs of Running.

## 1. Sign and letter weight

In [Action (1)–(2)](overlap_charged_action_dec25.md)
**6d9d9c3b0f2f35b0856586b211cf4c278dc2e548**
the original exponent is positive. In the centered
ket the bare derivative inserts $-X^TCX/2$.
This is minus the sum in [Running (1), Lemma 1, (3), (14)–(22)](overlap_running_witness_dec25.md)
**fc25eb5e0e1942bc56f8295f3e91f6762e24fed1**.
Both signs reverse together. The eigenvalue on
the scalar line is unchanged, and $\mathsf G_\infty$
fixes the sum. In the signed coordinates of
[Scalar §§1–3](overlap_charged_scalar_dec25.md)
**3c4ac85e8fb875b02a9c89d58229b48954abe62f**
the ordered Weyl pairs occur with opposite signs
and the coefficient vector is $v=(1,1)^T$.

Each stencil includes the inverse square of the
letter weight $h$. The input per root is $h^2U_N^ov$
at original depth $N$. At each step the root count
contributes $L^4$ and the transfer contributes
$L^{-3}\lambda_j$ with $3/4\le\lambda_j\le5/4$.
The short reading $P_3 U_0^o=1$ is divided by
$h^2$ to remove the weights. Thus per unit of
reference length $a_0$ the derivative and its
positive reciprocal are
$$
 \frac{L^{4N}}{a_0 c_{N,0}},
 \qquad
 b_N=\frac{a_0 c_{N,0}}{L^{4N}}
     =\frac{a\beta_0}{\beta_N K_N},
 \qquad a=a_0 L^{-N}.
$$
This uses the inverse on $v$. The other inverse
eigenvalue may be larger. Running §2 transfers
Scalar §§1–2 to the four antiperiodic axes.
[Original trajectory §3](overlap_antiperiodic_common_dec25.md)
**7b906167516995dad0b39bbe0d74309ae5ea4eb4**
uses sixteen modes for the actual output and gives
$3/4\le F'(0)\le5/4$ also on the refitted path.

## 2. Last level on each cube

[Selection §§1–2](overlap_full_action_selection_dec26.md)
**c47c278f5e4a4b6394f08b686e5bd419a4420732**
allows the countable fixed-level coordinates of
Running §6 on the same chosen massless trajectory.
For fixed physical side $d$ and two retained
depths at least $q$, the last-level logarithms
differ by at most the difference in the level
$q$ logarithms in absolute value plus twice
the bound in Tangent (2). The first difference
vanishes in the cutoff comparison. The bound
tends to zero as $q$ increases, uniformly in
$d\ge1$. After taking the cutoff limits, the
same bound holds between each endpoint and
its level $q$ value. Comparing two periods
and then increasing $q$ gives $\log K_\infty$.
At $q=0$ the comparison is with $\log 1=0$,
so the factors stay uniformly positive and finite.

[Inverse coupling (3)–(4)](overlap_occupied_running_dec24.md)
**52565373e8e22a80c3396679b6485691534042a8**
with Running §2 gives $\beta_N/\log(1/a)\to3/\pi^2$.
The fixed shift $2\kappa$ drops out of the limit.
The finite identity above uses the unshifted
$\beta_N$. In [Interaction §§1–2](overlap_joint_covariance_interaction_dec27.md)
**01bf2c4cddad5b79cf0fdea40aee47045217c994**
the amplitude $\mathfrak b$ is the mixed entry
of the two corrected mass columns in the original
zero-background law. By Running (22),
$$
 \frac{\pi^2 h^2}{\sqrt3\,a_0^3}\sqrt{\mathfrak b}
 =\frac{\pi^2 h^2}{\sqrt3\,a_0^3}
   \frac{a_0^3\beta_0}{\sqrt3\,h^2 K_\infty}
 =\frac{\pi^2\beta_0}{3K_\infty}>0 .
$$
There is no factor of two from a sum of mixed entries.

## 3. Flux and compact insertions

For [Issue 907](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/907),
operator Renko6626, OpenAI Codex, I checked the three
inputs at the [PR 914](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/914)
head **3bf0f32190306a4e27fc1fea2c0d90853a5b9426**
and integration **d6812d76610b046a5d98d170ee82ff9a2c13cab3**.
Here the flux notes use $h$ for parity and $N$
for the number $d/a$ of sites on one axis.

By [Anchors (1)–(2)](../overlap_d11_nonexact_center_flux_20261226/anchors.md)
**e686669dd2444546b08c5de651ab5e9fe3053b64**
the 28 odd labels have $Z_{B,0}=0$ identically
in the coupling. The minimal complex kernel
dimension two is attained on an open set with
positive Haar weight on each sufficiently fine
mesh. Coefficient nonnegativity gives $[m]Z_{B,m}>0$.
The untwisted denominator $Z_{0,0}$ is positive.
Thus in [Mass (M1)–(M3)](../overlap_d11_nonexact_center_flux_20261226/sheet/mass.md)
**4ff5f016387e56d8fc013c7a48c00c13d5b21057**
the numerator's gauge derivative and the term
from the denominator both vanish. With
$X_B=[m]Z_{B,m}/Z_{0,0}$,
$$
 R'_{B,u}=b_N X_B,\qquad
 \frac{R'_{B,2F}}{R'_{B,u}}=\frac1{2F'(0)}
       \in[2/5,2/3],\qquad R'_{B,H}=\frac{a X_B}{\kappa_W}.
$$
The last derivative is in measured Ward units.

In [Sources (18)–(19)](../overlap_d11_nonexact_center_flux_20261226/sources.md)
**dfe5aeeea49276fe93888dd2dfeebebd852e5d97**
the minus sign of the ordered two-slot integral
cancels the sign from skew contraction with
$C\Pi_x$. The weight $\operatorname{Tr}(\Pi_xP_0)/2$
sums to one on the minimal stratum. Higher nullity
has zero weight at this degree. Signed translations
with the compensating center change give the
exact site mean $a^4/d^4$. Dividing (M3) at
velocity $b_N$ by $aX_B/(d^4\log(1/a))$ therefore
leaves Tangent (4) times the Riemann sum in §2.
For a fixed nonnegative smooth compact profile
of positive integral this multiplier has a
positive finite limit at each sufficiently large
side and then in the period limit. The same
holds for the total multiplier in (4), giving
both directions of the two tests. This argument
requires no absolute quadrature estimate.

The sector growth of $X_B$, a uniform Ward slope
bound and a spatially varying kinetic fit remain
outside this result.

I reran [Running checks](check_overlap_running_witness_dec25.py)
**9b8d9b460e007837e263a89be8dbdadf8cc632dc**,
[Antiperiodic checks](check_overlap_antiperiodic_dec25.py)
**c8803e8c092a853e9a21ca2391c062212228b1a4**,
[Flux checks](../overlap_d11_nonexact_center_flux_20261226/check_flux.py)
**78bab713203a43eae3a6360e23bbf83cea3b468a**
and [Sheet checks](../overlap_d11_nonexact_center_flux_20261226/sheet/check_sheet.py)
**7eec94894d59f691603fa3be66b9011dddfee2ff**.
All passed, including numerical controls.
Independent rational checks covered 216 scalar
histories with 36 strict norm comparisons, all
64 flux labels, 864 matrix entries in 20 exterior
algebra examples and 18 volume and slope checks.

Signed by OpenAI Codex GPT-6 /root/folded_review,
internal AI reviewer under Li Botao, 27 December 2026 UTC.
