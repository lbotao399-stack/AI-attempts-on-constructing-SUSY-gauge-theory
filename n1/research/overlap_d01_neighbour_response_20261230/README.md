# An adjacent two-field reading that survives colour contraction

[Measured word](SeaHopping/Result.lean) · [Gauge invariance](SeaHopping/Contraction.lean) · [Uniform average](SeaHopping/Mean.lean) · [Endpoint table](SeaHopping/Table.lean) · [Replay](REPLAY.md)

Adjoint overlap construction [D01.2](../../milestones/catalog.md#d012), task `overlap-adjoint-20261205`, [issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305). The direct input is the [open endpoint package](../overlap_d01_open_endpoint_20261230/README.md) at `259aab2d2465a3979dbeee387f2efa62e2d365ed`. Shaoyang Guo (`guoshaoyang-pku`) operated GPT-6.3 Astra to derive the estimates, implement the proofs and check them.

The earlier endpoint example put the transporter in both the row and the test. Summing the terminal colour cancels those two copies. Here the two bare rows are **fixed coordinates at distinct sites**. The only link in their test is a single adjoint entry. Summing the colours leaves a genuine hopping insertion. Its gauge-invariant average has a positive lower bound uniform over the entire positive sea mass range.

## Statement at the original stage

Use the [four-antiperiodic residual stage](../mass_gap_u1_post_map140_actual_sources_20261229/XuGap/ActualU1ResidualStageDec30.lean) with $\rho>0$, $0<m=a_{\rm lat}\rho\le1$ and $n\ge2$ sites per side. Set
$$
d_2=4/25,\qquad d_n=1/4\quad(n\ge3).
$$

Write $T_\mu$ for the [original shift](../mass_gap_u01_finite_input_20261228/ActualFiniteSU2OverlapU01.lean) including the seam, $F_\mu=\gamma_\mu T_\mu$, and $e_{xla}$ for the coordinate at site $x$, Weyl index $l$ and adjoint colour $a$. Let $W(f,w)$ denote the [ordered two-field read](../overlap_d01_root_orthogonality_20261230/SeaRoots/Signed.lean) with inputs $f,C\overline w$, including the original overlap dressing. Use one original vacuum divisor $Z$. Define
$$
S_{x\mu l}=\frac13\sum_{a=0}^2 W\big((F_\mu)_{xla,\cdot},e_{xla}\big).
$$
The [integrand at each actual height](SeaHopping/Contraction.lean) is gauge invariant after colour contraction. [Summing heights first](SeaHopping/Singlet.lean) gives the same $S$. With equal weights on all $x,\mu,l$,
$$
-\operatorname{Re}\operatorname{avg}_{x,\mu,l} S_{x\mu l}\ \ge\ d_n/8 .
$$
In particular at least one triple fixed for this stage has $-\operatorname{Re} S_{x\mu l}\ge d_n/8$. This is $1/32$ for $n\ge3$ and $1/50$ for $n=2$. [The normalized sum](SeaHopping/Mean.lean) repeats each triple three times, once per colour. The selection is made after integration and does not depend on the sampled gauge field.

Fix this triple. Put $y=x+\hat\mu$ and take $i$ to be the [unique nonzero column](SeaHopping/Monomial.lean) in row $l$ of $\gamma_\mu$. It has the opposite Weyl sign. Let $\lambda$ be this unit entry times the seam phase at $x$. Write $R$ for the real adjoint representation and $r=R_{ab}(U_{x\mu})$. Both endpoints use the same ordered profiles $f=e_{yib}$ and $g=C\overline{e_{xla}}$ throughout. Define $M=\overline\lambda S_{x\mu l}$. [Cyclic colour rotation](SeaHopping/Colour.lean) proves that the same $M$ works for every $a,b$.

| Recorded test on this pair | Signed reading | Lower bound in modulus |
| --- | --- | --- |
| Any bounded test of height alone | $0$ | $0$ |
| Continuous polynomial $r$ | $M/3$ | $d_n/24$ |
| Bit $2\mathbf{1}_{r\ge0}-1$ | $M/2$ | $d_n/16$ |
| Event $\mathbf{1}_{r\ge0}$ | $M/4$ | $d_n/32$ |

The last two attain the maximum modulus among all tests of the fundamental link with values in the complex unit disk and the real interval $[0,1]$, respectively. The [continuous witness](SeaHopping/Result.lean) is at least $1/96$ for $n\ge3$ and $1/150$ for $n=2$. The bare inputs have disjoint support. Their overlap-dressed versions need not.

## Why the lower bound persists

Write $N=12 n^4$, $\chi$ for the grading and $H=\chi X$ for the Hermitian Wilson kernel. On the support of the original density take
$$
\epsilon=\operatorname{sgn}H,\quad P=H\epsilon,\quad J=\chi\epsilon,\quad
D=(1+J)/2,\quad K=(mI+(1-m)D)^{-1}(I-D).
$$
Use $A=[\chi,H]=X-X^*$, $Q=[\chi,\epsilon]=J-J^*$ and $\langle A,Q\rangle=\operatorname{Re}\operatorname{tr}(A^*Q)$. We need a signed trace, since squaring a matrix norm can discard the correlation with the measured link.

**Separate the Wilson bands.** For $1/2\le |u|,|v|\le57/8$ the [scalar estimate](SeaHopping/Scalar.lean) is
$$
(u-v)^2\le \tfrac14+\tfrac29(u^2-v^2)^2+
  \tfrac{57}{8}(u-v)(\operatorname{sgn}u-\operatorname{sgn}v).
$$
For opposite signs use $|u-v|\le57/4$. For equal signs put $t=|u-v|$. Then $|u+v|\ge1+t$ and $t^2\le 1/4+2t^2(1+t)^2/9$. The last inequality follows by expanding $(t^2-16/25)^2+(t-4/5)^2(2t+4/5)$ and retaining the nonnegative remainder. [Sum in an eigenbasis](SeaHopping/Sum.lean) with weights given by the squared moduli of the entries of $\chi$. The [admitted Wilson estimates](SeaHopping/Bands.lean) supply both spectral bounds and identify the sign. Since $H^2=I+G+E$ for a [commuting Gram sum](SeaHopping/Gram.lean) $G$ and $\|E\|_{\rm op}\le3/4$, the commutator with $H^2$ has squared Frobenius norm at most $9N/4$. Thus
$$
 \|A\|_F^2\le 3N/4+(57/8)\langle A,Q\rangle.
$$
The [literal shift count](../overlap_d01_coordinate_budget_20261230/SeaFloor/Floor.lean) gives $\|A\|_F^2\ge8N$ for $n\ge3$ and $\|A\|_F^2\ge16N/3$ on the two-site side. The [latter case](SeaHopping/Jump.lean) keeps the coincident forward and backward destinations. We get $\langle A,Q\rangle\ge4Nd_n$.

**Keep the mass correction.** The [resolvent identity](SeaHopping/Imaginary.lean) gives $2(K^*-K)=Q+(1-m^2)QKK^*$. Using $A=JP-PJ^*$, cyclicity gives $\operatorname{tr}(AY)=\operatorname{tr}(PQY)$ for $Y$ commuting with $J$. Apply this to $Y=QKK^*$, using $Q^*=-Q$. The [exact identity](SeaHopping/Response.lean) reads
$$
4\operatorname{Re}\operatorname{tr}(AK)
=\langle A,Q\rangle+(1-m^2)\|P^{1/2}QK\|_F^2 .
$$
In particular $m$ can approach zero through positive values without a loss in the lower bound.

**Pass to actual insertions.** We have $A=\sum_\mu(F_\mu-F_\mu^*)$. Since $\chi F_\mu\chi=-F_\mu$ and $K^*=\chi K\chi$, the [forward and backward contributions](SeaHopping/Orient.lean) to the real signal are equal. Each forward diagonal entry is the [pairing](SeaHopping/TraceRows.lean) with $e_{xla}$. The ordered word contributes its negative. Hence $-\operatorname{Re}$ of the sum of forward words is at least $Nd_n/2$ after [integration](SeaHopping/RealSum.lean). There are $4N$ rows. This accounts for the sign and the divisor eight.

At a true height $c$ the contraction before integration is
$$
-\mathrm{sea}(U)\operatorname{tr}
  \big(\Pi_{xl}F_\mu E_c K\big),
$$
where $\Pi_{xl}$ keeps all colours at $(x,l)$ and $E_c$ is the first-slot height projection. All operators transform by the same frame conjugation, and [the pin commutes with the frame](SeaHopping/Pin.lean). The [nine-term expansion](SeaHopping/Expansion.lean) multiplies the fixed rows by $\lambda R_{ab}(U_{x\mu})$. There is no second transporter in the bare pair.

## What the extra information buys

The following argument works for **any** open walk $p:x\to y$ with $x\ne y$. It gives the table for one edge. Let $u$ be its fundamental transporter. Define $t_k=\sum_b R_{kb}(u)e_{yib}$ without a seam phase. Orthogonality [resolves the first row](SeaHopping/Inverse.lean) as $e_{yib}=\sum_k R_{kb}(u)t_k$. Project the first slot at its actual height before taking any absolute values. Rows $t_k$ are rooted at $x$ and transform by pullback under a change at $y$, even on a path that visits $y$ earlier. The raw coordinate $e_{yib}$ alone has no such property.

For a bounded disk test $\phi(u,c)$ the resulting [exact reduction](SeaHopping/Projection.lean) is
$$
V_{\rm raw}(\phi)=\int R_{ab}(u)\, V_{\rm match}(\phi(u,\cdot))\,du .
$$
Here $du$ is normalized Haar measure and the inner value uses $t_a,C\overline{e_{xla}}$ and the original law. To obtain the formula, first average the far endpoint holding the entire tagged test. Only then can a colour change at $x$ annihilate $k\ne a$. The inner reading at the constant one is $W(t_a,e_{xla})$, equal to $M$ in the selected one-link example. Apply the [Haar moments](../overlap_d01_open_endpoint_20261230/SeaEndpoint/Half.lean) of orders one absolute and two to get the [signed entries](SeaHopping/Readings.lean).

For **any measurable compression** $B(c)$, the [joint disk optimum](SeaHopping/Attain.lean) with information $(u,B(c))$ is exactly one half of the matched disk optimum with just $B(c)$. Each fixed $u$ section gives the upper bound after integration against $|R_{ab}|$. Multiplying one optimal matched test by the sign of $R_{ab}$ attains it. This works at every resolution between that bit plus $B(c)$ and the full pair $(u,B(c))$. For constant $B$ the matched optimum is $|M|$. Since the raw mean is zero, replacing a real test $h$ in $[0,1]$ by $2h-1$ gives the [event optimum](SeaHopping/PathOnly.lean). For nonconstant $B$ the matched optimum may depend on height phases.

## Scope

Only the colour contraction enjoys the stated gauge invariance. The individual recorded matrix entry depends on endpoint frames. This is one lattice spacing, with fixed bare slots and the given positive sea trajectory. No strictly massless inverse, positive physical separation, continuum identification, higher-word estimate or nonzero condensate follows. This work requests no status or score change.
