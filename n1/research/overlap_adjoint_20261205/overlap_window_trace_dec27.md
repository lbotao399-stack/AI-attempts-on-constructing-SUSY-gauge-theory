# A trace norm estimate for one sharp line between moving charged insertions

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D01.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 27 December 2026 UTC.
Input **3c224c115238f14636d60ee7cc8986a7efe54bb3**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**,
Proposition 118.6 and Lemma 118.7, pp. 954–955, for the
shared substitutions. Assume the estimates of §§7–16 and
118–120 used in the cited adjoint inputs. Use the selected
massless four-axis antiperiodic SU(2) adjoint Majorana
half-overlap, periodic fundamental links, angle zero,
trivial imposed center, original vacuum and all saturations.
Take the cutoff limit at fixed selected period first.

* [Births (1)–(5)](overlap_window_births_dec27.md)
  **e8ac851cc4f28900c49ad6a8e7790190d3a6fef2**.
* [Decay (1)–(3), §4](overlap_window_decay_dec27.md)
  **2744ecf76ac37fc8f137dc6aca1c0f59a11a3952**.
* [Pairs §§1–3](overlap_window_pairs_dec27.md)
  **db984a03581aa0f7313980b9e4791db7bda145ec**.
* [Bands §§1–2](overlap_window_bands_dec25.md)
  **24801a6b77d501192ade4c287d3d185c4651a5b4**.
* [Regulator §1](overlap_spin_regulator_dec25.md)
  **e659b37f56ac5a4ba1bd13e4b9806ae4b4310ef4**.
* [Fine measures §§1–2](overlap_charged_measures_dec25.md)
  **c95dc4d0c3ae2887d4650edd39ced0b3a5014bcc**.
* [Exterior §1](overlap_spectrum_exterior_dec25.md)
  **fb94676393851a3b4e089dc5dd2e883c0c5c85b0**.

## 1. Variation weighted by the physical height

Use Births (1)–(4) at two levels $t,u\ge\epsilon N$, with a fixed
$\epsilon>0$. Use the same history up to the signs in the measured
rows. The marks include the factor $q=q_N$ of the charged mass
tangent, $a=a_N$, $q\asymp a/(1+N)$. Use the two crossing
contractions of Pairs (4), with their actual charge matrices,
keeping the order of the two slots of the first mark. Put one
of the two lines at a fine singular height $c$ and keep the other
uncut. On an invertible draw write $T_c$ for the resulting number
after summing the sites and colors with the prescribed profiles.
Use $K=D^{-1}-1$ for the centered propagator. Work with
$\mathbb E_0$, the probability $p_0\,d\mu/\mathcal Z$ and the
actual conditional history. Thus $T_c$ has the two powers of $q$
and the original Pfaffian weight occurs in $\mathbb E_0$. On the
other strata use the undivided rule of §3 below.

Assume the two position sets have distance at least $2\Delta>0$
in the physical torus. Take $N$ sufficiently large for both
enlargements in Births (5) to be within $\Delta/2$. Allow a joint
profile $h(i,j)$ on the two sets of sites with
$$
 h(i,j)=\langle v_j,u_i\rangle,\qquad
     \sup_i\|u_i\|\le1,\qquad \sup_j\|v_j\|\le1 .
$$
Use any complex Hilbert space and inner product linear in the
second variable. The profile may depend measurably on the draw
and must be common to the heights. This includes products of
bounded profiles, and gives a bound by the sum of the costs for
an absolutely convergent sum of products. The analogous bound
with arbitrary signs on each **position pair** would be stronger.

**Theorem 1.** For either ordered line, on the opposite-charge
test,
$$
        \mathbb E_0 \sum_{c>0}\frac c a |T_c|
                       \le C_{d,\epsilon,\Delta}.                  \tag{1}
$$
The sum uses the distinct heights of the original overlap operator
on that draw. The result includes the microscopic choices $t=N$,
$u=N$. At height $c$ the whole eigenspace is used, with no choice
of basis in it. For any positive $M$ and any bounded assignment
of modulus at most one on heights $c\ge aM$, the integrated cost
of the high part is at most $C_{d,\epsilon,\Delta}/M$. This is
uniform before taking the cutoff limit. It also controls the sum
of absolute values on every partition of that part, even a
partition depending on the draw.

## 2. Crossing the gap with the uncut inverse

Take coordinate projections $P,Q$ on deterministic fine envelopes
of the two enlarged sets, still at distance at least $\Delta$.
For an operator $T$ let $\|T\|_1$ be the trace norm,
$\|T\|_2$ the Hilbert–Schmidt norm and $\|T\|$ the operator norm.
On invertible draws put $V=D^{-1}$ and
$$
       Y_U = q^2\sum_{x\in U,y} r(x,y)^2 \|K(x,y)\|_2^2,\qquad
       Y=Y_{\rm torus}.
$$
Here $x,y$ are the fine positions, $r$ is physical torus maximum
distance and the blocks include spin and color. Since $K^*=-K$,
the same formula holds summing on second endpoints in $U$.
By Decay (1) and Bands (3) with the endpoint estimate,
$\mathbb E_0 Y\le C_d$ and $q^2\mathbb E_0\|V\|_2^2\le C_d/a^2$.
We prove the following more local version of the trace estimate.
Use $P,Q$ also for their position sets.
$$
 \frac{q^2}{a}\|P K Q\|_1
   \le C_\Delta\sqrt{Y_P Y_Q}
                 + C_\Delta\frac{q^2}{a}e^{-b_\Delta/a}\|V\|_2^2,
                       \qquad b_\Delta>0 .                         \tag{2}
$$

Take $\phi(x)$ one within $\Delta/4$ of $P$, zero at distance
$\Delta/2$ or more and linear in distance between. Let $J$ denote
the projection outside the two open $\Delta/8$ neighborhoods
of $P,Q$. Then
$$
   P K Q=P[\phi,V]Q=P V[D,\phi] V Q,\qquad
   [D,\phi]=J[D,\phi]J+E,\qquad
   \|E\|\le C_\Delta e^{-b_\Delta/a}.
$$
Indeed on an omitted block one endpoint is in one of the two
neighborhoods. If the other endpoint is within $\Delta/8$
of that endpoint, $\phi$ agrees at both points. At longer
distances the exponential block bound of Decay §1 gives the
estimate for $E$ by the row and column sums. Also
$\|[D,\phi]\|\le C_\Delta a$ by Decay (3). On the separated
rectangles $P,J$ and $J,Q$ the identity in $V=1+K$ drops out.
Consequently
$$
 \|PVJ\|_2\le 8\sqrt{Y_P}/(q\Delta),\qquad
 \|JVQ\|_2\le 8\sqrt{Y_Q}/(q\Delta).
$$
Apply $\|A B C\|_1\le\|A\|_2\|B\|\|C\|_2$ on both terms.
This gives (2). Its last term has mean
$O_\Delta(a^{-3} e^{-b_\Delta/a})$ at fixed $d$.
This use of the spatial gap is on the uncut line. A sharp
projection inserted in the middle of this argument would
destroy the inverse identity.

## 3. The ordered determinant

For the first line put any measurable phases $z_c$, $|z_c|\le1$,
on the distinct heights. Then
$$
   \left\|\sum_{c>0} z_c(c/a) E_c K\right\|
       \le \frac1a
$$
by normality and $|K|=\sqrt{1-c^2}/c$ there. With the positions
and the appropriate spin coordinates restricted, each of the
two terms of Pairs (4) has the form
$$
                 \sum_{i,j} h(i,j) A_{ij} B_{ij}.
$$
Here include the color index with its position. $A$ is a
rectangular submatrix of
$q H_t(\sum_c z_c(c/a) E_c K) C^{-1} H_u^T$ and $B$ uses $q K$
on the second contraction. In these formulas $C$ is the charge
matrix. By Births (2), support of the rows and site locality
of $C^{-1}$,
$$
       \|A\|\le C_\epsilon q/a,\qquad
       \|B\|_1\le C_\epsilon q\,\|P K Q\|_1 .
$$
In fact the spin partner maps and the charge matrix are
contractions. The restriction to the first coordinates of the
three color lines is a projection at each end. The same calculation
works in the reverse assignment of the filtered line.

Entrywise multiplication of $A$ by $h$ is contractive in operator
norm. To see this take the conjugate Hilbert space and sandwich
$A\otimes 1$ by the two maps taking coordinate vectors into their
tensor products with $\bar v_j,\bar u_i$, respectively, using the
adjoint of the row map on the left. The displayed sum is the
trace pairing against $B^T$. Retaining both terms with the
determinant sign, then choosing $z_c$ to remove the phase of $T_c$,
gives
$$
        \sum_{c>0}(c/a)|T_c|\le C_\epsilon(q^2/a)\|P K Q\|_1 .     \tag{3}
$$
On the invertible set the two complete-line signs for opposite
chiralities cancel the minus on the crossing determinant. A
same-chirality match is zero. At $p_0=0$ the four ordered slots
have to fill the whole kernel, so the contribution is at
$(0,0)$ alone, with exactly the top coefficient of Fine measures
and Pairs. The only possible kernel dimensions in the two
chiralities are $(2,2)$ for opposite charges and $(4,0)$ or
$(0,4)$ for equal charges. No division by a singular vacuum is
being used. The positive undivided readings at zero are controlled
by Births (5) and the fixed gap. These facts and (2) prove (1),
including the rule that a surviving singular term is wholly low.

For an additional nonnegative weight on $A$, the fixed observed
history through level $s$, (2)–(3) after integration are controlled
by the positive $r^2$ measures of Pairs §3, plus a positive measure
of vanishing total mass from $E$. This follows from
$\sqrt{Y_PY_Q}\le Y$ and Fine measures (2), summed over the
orientations. Thus all the weighted variations in (1) have a
common dominating sequence on $A$ converging in total variation
after the selection there. Here and below the history variable
$A$ is distinct from a matrix in the trace pairing.

For position restrictions to an axis strip of width $\eta$ in
the first variable, the estimate has a further factor
$O_d((\eta+a_t+a)^{1/2})$ on the first term in (2) after
integration. Indeed the expectation defining $Y$ has constant
first marginal on fine sites. A shift of the background is a
unitary shift with the spin seam signs, preserving the squared
block norms, $p_0$ and the original gauge measure. The conditional
history integrates to one in this bound. The enlarged strip has
fraction at most $C_d(\eta+a_t+a)$ of the fine sites. Apply
Cauchy–Schwarz to the two $Y$ factors. The same proof applies
at the second endpoint with $a_u$. It gives the same estimate
against arbitrary extra multipliers bounded by one. The
exponentially small remainder may be used unchanged.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
