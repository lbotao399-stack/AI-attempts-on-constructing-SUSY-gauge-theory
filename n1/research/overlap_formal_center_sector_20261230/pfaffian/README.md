# One-Majorana mass coefficients and saturation on twisted tori

[Issue #1655](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1655)
· task `overlap-formal-center-sector-20261230` · route `adjoint_overlap`
· Pfaffian supplier for D11/A09 and paper step 03, with interfaces to 02 and 04.
Human operator Renko6626. OpenAI Codex, with separately attributed
same-family AI review in [the receipt](receipt.md).
The maintainer owns [#1639](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1639).
No edits to formal, paper, the registry, the research index or any assessment.
The current [D11 criterion](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2132234d97c878a75827fbc268fe8642d228f42d/n1/milestones/catalog.md#L10112-L10135)
concerns the original hierarchy through limits. This finite supplier makes
no grading proposal.

## Main results

Use $V=N^4$ with even $N\ge2$, four independent antiperiodic seams,
$K=6V$, one $2K$-component Grassmann field in increasing site/spin/color
order and the original positive exponent. The periodic fundamental links
have measure $d\mu_B=\prod_p W_\beta((-1)^{B_p}U_p)\prod_e dU_e$.
Here $W_\beta$ includes the smooth convolution and unnormalized fundamental
trace at angle zero. Only the closed binary background $B$ is external.
The dimensionless Wilson mass, the half in $D=(1+\Gamma\,\mathrm{sign}H)/2$
and $D_m=D+m(1-D)$ are fixed. The physical vacuum remains untwisted.

For a fixed ordered $2r$-field insertion $P$, let $F_P(m)$ be its
undivided Berezin integral, $d=K-r$ and
$S_j(P)=F_{P L^j/j!}(0)$, $L=\lambda^T C\lambda/2$.
Then
$$
 F_P(m)=\sum_{j=0}^d m^j(1-m)^{d-j} S_j(P),\qquad
 [m]F_P=S_1(P)-dS_0(P).
$$
[Identity and signs](identity.md) gives the inverse transform, moving-row
terms, saturation threshold, odd Laurent coefficient, and exact criteria
for division. A symbolic eight-slot example gives $-36/25$ for a complete
balanced derivative and $-18/25$ if the equation and subtraction are frozen.

Let $h=(b_{12}b_{34}-b_{13}b_{24}+b_{14}b_{23})\bmod2$.
For $p(m)=\mathrm{Pf}(CD_m)$ and $Z_B(m)=\int p(m)d\mu_B$, use
$z_h=[m^h]Z_B(m)>0$ **only when established**. Odd parity forces
$Z_B(0)=0$. Local link signs preserve coefficients after compensating
$B$ by a coboundary and pulling back all insertions. They cannot
change the six periods. In particular the odd massless vacuum and
the positive untwisted one already rule out a blanket equality of
all external weights.

| Result | Scope and evidence |
|---|---|
| [First missed degree and variance](degree.md) | The leading law $[m^h]p\,d\mu_B/z_h$ dominates every massless fine source measure through field degree $2h+2$. It misses a positive gauge-invariant response at degree **four for even parity, six for odd parity**, on every class at sufficiently fine even side. The proof uses the pinned fixed-smooth index and compactness inputs. The explicit $N\ge96$ construction proves an index and a lower bound on nullity only. |
| [Marked minors](degree.md#keeping-all-spectral-marks) | A sharp constant-one inequality for absolute paired column determinants controls total variation, including zero slots. There is also an exact all-coordinate sum of squares. For higher strata the direct positive-mass estimator has variance of order $m^{-2k}$ at fixed sufficiently fine side for the specified insertion. |
| [Low ordinary lists](envelope.md) | A scalar test is equivalent up to a fixed radius change for unrestricted low rows. It suffices for the specified physical rows under the hypotheses of #907 (20)–(21). The looser full-mass, infinite-series bound diverges even optimized field by field. No divergence of the actual physical norm follows. |
| [Port adapter](bridge.md) | Exact symmetric-square to real-adjoint basis change, orientation, Fock.pf row rule, transported sources and requirements for the remaining YM elaboration. |

## Verification and open conditions

From this directory, with Lean 4.19.0 or 4.32.0 on PATH, Python 3.12 and
SymPy 1.14.0, run

```sh
python3 -I -B replay.py
```

No Git checkout or network is required for this command. Add
`--repository ../../../..` in a checkout containing the historical
input commits. [The receipt](receipt.md) records the exact commands,
full pins, separate port checks, finite fixtures and review limits.
The five standalone modules and their audit import Std and local files
only. The proof of [Laplace transfer](Laplace.lean) is conditional on
the ordinary empty value and signed row recursion. Neither the full port
nor paper step 03 is certified here.

First missing quantitative estimate for this external response is
uniform control of the integrated low-list scalar in [equation (5)](envelope.md)
or a sharper estimate for the actual rows. The first missed degree
uses the unrestricted fine field algebra and a bounded gauge event.
Detection by a particular physical row dictionary needs another proof.
Other open obligations for this supplier include the direct port instance,
formal spectral and gauge-integral proofs, a numerical onset for the
exact higher strata, calibrated physical insertion factors, unscaled
relative flux weights and any common cutoff/volume limit of these
responses. No general-angle statement, SUSY restoration, interaction
witness or reconstruction is inferred from these finite results.
