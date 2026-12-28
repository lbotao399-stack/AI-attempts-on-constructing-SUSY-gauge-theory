# Two charged probes at different insertion levels and separated positions

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D01.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 27 December 2026 UTC.
Input **7bbd864741e7dbca745d340db1627e0cbf5883cf**.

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
* [Bands (1)–(5)](overlap_window_bands_dec25.md)
  **24801a6b77d501192ade4c287d3d185c4651a5b4**.
* [Endpoint (1)–(5)](overlap_window_endpoint_dec25.md)
  **9c8fe481bdc96be0648e7b814fb8fcbeb39fa02f**.
* [Dilation (5)](overlap_window_height_dec25.md)
  **6eb0fd3df8c0db58bd47902b2c02970ed8ea759f**.
* [Fine measures §§1–2](overlap_charged_measures_dec25.md)
  **c95dc4d0c3ae2887d4650edd39ced0b3a5014bcc**.
* [Output density (1)–(3)](overlap_mixed_density_dec25.md)
  **d9614d156fe8705e2ec60d5159c7d216ebeb1789**.
* [Kernel rule (1)](overlap_spectrum_exterior_dec25.md)
  **fb94676393851a3b4e089dc5dd2e883c0c5c85b0**.
* [Mixed §§2, 4–5](overlap_window_mixed_dec27.md)
  **d81a56bc8b44ddb2208da0238cea0840ec133e47**.
* [Running (1) and §§2–4](overlap_order_running_dec26.md)
  **ba6bc61899545c7db2ba84f64bdcf0d81f561da5**.
* [Signed lifts §§1–4](overlap_antiperiodic_hierarchy_dec25.md)
  **d952bce1348f10fc89a440d6ccea41c82a26e0b8**.
* [Four-sign limits §3](overlap_spin_limits_dec25.md)
  **c6e4c1918bb588a343d9d1e9d32e0a35983d266a**.
* [Decay (1)–(9)](overlap_window_decay_dec27.md)
  **2744ecf76ac37fc8f137dc6aca1c0f59a11a3952**.
* [Joint §§2–3](overlap_window_joint_dec27.md)
  **31845068d9861de3d26d7bdcb9c5463bc9dacf38**.

## 1. A smooth simultaneous separation of the two heights

Use the fixed physical volume and zero-mass history of Births.
Choose $t=t(N),u=u(N)$ with $\liminf\min(t,u)/N>0$, including
either or both equal to $N$. Take (4) of Births at $t$ and $u$,
each with its own sign. The two marks have separated physical
supports. Use one common history, **including** when $t\ne u$.
Take the two heights on the fine contractions in order of the
two slots of the first mark. Retain the determinant signs in that
order. On singular fields take the top coefficient at $(0,0)$.
The original vacuum is unchanged.

In addition to the independent scalar filters allow an extra joint
weight on positive heights
$$
  \Psi(c,c')=\langle V(c'),U(c)\rangle,\qquad
  \sup_{0<c\le1}(\|U(c)\|+c\|U'(c)\|)\le K_0,                      \tag{1}
$$
and the same bound for $V$. Use the same inner product convention
as Joint (1). The $C^1$ vector functions and their common finite
dimension may depend measurably on all draws and the cutoff, with
$K_0$ independent of them. They are common to the positions of
the pair. Use any given bounded value at $(0,0)$. For example take
components given by smooth log-scale bands
$\zeta(2^j c/e_N)$ with $\zeta$ supported in $[1/2,2]$ and $e_N>0$.
Any finite ranges of $j$ with endpoints varying with $N$ have the
same bound in (1). This allows a sum of products using the same
band on both lines. A choice of phases on these components also
gives an absolute sum bound for the individual same-band readings.

**Claim.** For every countable list of such weights and sequences
of levels, on one common further selection the ordered coefficients
converge with scalar filters $w(c/e_N)$ and $w'(c'/e'_N)$ for
any two units from a countable prescribed list of positive units,
including $a_N$ and $q_N$. Here $w'$ denotes another profile.
Use $C^1$ profiles constant at both ends outside a compact
transition interval in $(0,\infty)$. Allow continuous joint
position tests supported away from the diagonal, pairs of
separated coordinate boxes with any fixed faces and either
boundary convention, and bounded Borel multipliers of $A$.
Include the actual reference columns at both levels.

After that limit shrink the two smooth low windows independently.
The four low and complementary assignments have limits. Include
the whole possible surviving positive bottom term together with
the specified kernel contribution. The sum is the unfiltered
reading with the same joint weight. At weight one and common
birth in fixed reference coordinates this recovers the original
uncut joint limit. With unequal births the uncut reading refers
to the literal pair on that common history. For weight one the
smooth **high** term in units $c/a_N$ vanishes as its threshold
increases, with the uniform estimate of Decay (9).

## 2. A vector estimate before using the observed rows

Put $R=i q_N K$ on invertible fields. It is Hermitian with the
modulus at positive height $c$ given by $q_N\sqrt{1-c^2}/c$.
For a vector function $U$ as in (1) put
$$
   f(x)=x\,U\big(q_N/\sqrt{x^2+q_N^2}\big).
$$
Thus $\|df/dx\|\le K_0$ by the chain rule, also at $x=0$.
In the eigenbasis of $R$, each matrix entry of the commutator
with multiplication by $\phi$ is a scalar matrix element of
$\phi$ times the vector difference of $f$ at two eigenvalues.
Consequently
$$
   \sum_j\|[\phi,f_j(R)]\|_{\rm HS}^2
            \le K_0^2\|[\phi,R]\|_{\rm HS}^2 .                     \tag{2}
$$
This is pointwise and independent of the vector dimension.
Multiplying $U$ by the scalar profile $w(c/e_N)$ costs at most
$M(w)=\sup_{v>0}(|w(v)|+|v\,dw/dv|)$ times $K_0$ for the new
bound. This uses the true height $c$ without dropping the
factor $\sqrt{1-c^2}$ in the conversion.

Restrict $H_t,H_u$ of Births to boxes of first and second positions
at distance at least $2\Delta>0$. For $N$ large their fine slot
supports are at distance at least $\Delta$. Define
$$
       X_{N,j}(U)= -i H_t f_j(R) C^{-1} H_u^T
$$
using the indicated signs on the rows. Write $r$ for the
physical torus maximum distance. By (2) and Births (2),
$$
 \sum_j\|X_{N,j}(U)\|_{\rm HS}^2
   \le C_\epsilon K_0^2\Delta^{-2}
              \sum_{o,o'} r(ao,ao')^2\|R(o,o')\|_{\rm HS}^2 .      \tag{3}
$$
Indeed take a real separator of Lipschitz constant at most
$1/\Delta$ as in Decay §4, then apply the two operator bounds.
The charge matrix is site local and unitary.

For opposite signs the entry on an ordered pair of spin lines
has crossing contribution
$$
 \sum_j\left(
   X_{N,j}(U)_{11} X_{N,j}(\bar V)_{22}
   -X_{N,j}(U)_{12} X_{N,j}(\bar V)_{21}\right).                   \tag{4}
$$
Indeed the Pfaffian crossing sign is minus on the determinant
and the two line signs give another minus. The row for $\bar V$
uses the conjugate vector function **before** the factor
$-i$ and functional calculus. Thus the product of weights for
each assignment is precisely (1), also for complex components.
Both internal contractions vanish. Equal signs give zero on
this stratum. Summing absolute coefficients over pairs of
positions costs at most the product of the two square roots
in (3) by Cauchy–Schwarz. In the same-band example, one can
first sum absolute values over $j$ inside this estimate.

For every singular contribution use Births (5) twice. Since
four slots are available, opposite signs require exactly two
kernel coordinates in each chirality and equal signs require
four in the chosen chirality. This leaves only the top, bounded
on separated boxes by the corresponding enlarged fine measure
with the factor of Births §2. No test is made on a partially
filled zero space.

## 3. Common selection and removal of the endpoints

For the history variable use the positive measures on $A$
obtained by weighting the two fine position variables of Fine
measures (1) by $r^2$, including all ranks. Their masses are
bounded and their limits exist in total variation on a common
selection by Bands §2. Explicitly, Decay §1 justifies Endpoint (1)
on this spin. Cut out a neighborhood of the diagonal, approximate
the remaining continuous weight by sums of separated products
of smooth profiles and use Output density on the empty final
coordinate. The bounded reference changes of Births have limits
on a further selection. Uniform mass off the diagonal bounds the
approximation error there, then Endpoint (1) bounds the discarded
part. This works for both sign pairs. The right side of (3)
averaged with any nonnegative weight on $A$ is bounded by a fixed
multiple of the sum of these measures against that weight, by
Fine measures (2). The same domination holds for the singular
terms above since the enlarged supports still have a gap.

For fixed boxes first take a countable dense family for $M$ on
each compact transition range with the two end constants. Select
all Gram products of the arrays in (3) for the scalar filters
in that family, separately in each given vector construction.
Select also the bounded scalar readings (4) on countable simple
history multipliers and a dense list of continuous position
tests, the singular readings and the finite reference matrices.
For box boundaries one can use the marking procedure of Joint §3.
For precision first work in rational separated outer boxes.
For each countably listed array push the sum of its squared
entries integrated against $\mathbb E_0$ to each position axis
of each of the two boxes. Include the positive singular masses
there as well. Mark all atoms of weak limits, the seam endpoints
and a countable dense set. Select for the marked subboxes. An
unmarked face has arbitrarily small limsup strip mass on that
list, so Cauchy–Schwarz extends the readings to every requested
subbox. Products of separated boxes on the torus can be split
into finitely many such pairs with rational outer boxes and a
positive gap. No uniform site marginal on a selected draw is
required.

History multipliers extend from a countable generating algebra
by $L^1$ approximation against the limiting positive control
measures and the variation convergence just proved. Continuous
position tests extend by uniform approximation, using a finite
separated product cover and partition of unity if necessary.
Bound (3) on differences with the factor $M$ extends the filters.
Take a common selection over fixed periods and levels and all
the countable choices. In this argument (4) with bounded tests
is a bounded bilinear pairing on the two families of arrays in
the mean squared norm on the boxes. It passes to their limiting
Gram spaces by the same Cauchy–Schwarz inequality.

To see the lower endpoint assertion take $w_b(v)=\chi(v/b)$ with
$\chi=1$ on $[0,1]$ and zero above two. In each limiting Gram
space the vectors of the differences
$w_{2^{-j}}-w_{2^{-j-1}}$ have all finite sums with arbitrary
unit signs uniformly bounded by (3), since the profiles overlap
a bounded number of times and their logarithmic derivatives are
bounded. If the low vectors failed to be Cauchy there would be
arbitrarily many disjoint index blocks whose sums have norm
bounded below. Independent signs on those blocks give a sum
of expected squared norm at least the number of blocks times
that lower bound squared. This contradicts (3). Differences
from adjacent dyadic transitions at arbitrary widths, or between
two fixed transition shapes, tend to zero by the same argument
on a geometrically separated subsequence of any putative
exceptions. Apply the limiting pairings to these norm limits
and their complements. On singular fields keep the value at zero
on both slots. This proves the four assertions, with independent
orders of removal on the two lines. The high endpoint for
$\Psi=1$ follows directly from Decay §4.

These results concern the charged sector and separated positions.
They leave hard jumps on the two increasing levels, slower
insertion sequences, neutral and odd probes and the propagator
between two fixed retained rows open. There is no increasing
volume estimate or proposed change of grade here.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
