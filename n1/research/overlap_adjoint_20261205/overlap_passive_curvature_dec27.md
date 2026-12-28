# Removing the measured curvature coefficient before a physical hit

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E10.2, E08.2 and E12.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 27 December 2026 UTC.
Input **4389351951c3d0d7d885a6ddcad02f286ae80fcb**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**,
Proposition 118.6 and Lemma 118.7, pp. 954–955, for the
shared substitutions. Assume the estimates of §§7–16 and
118–120 used in the cited adjoint inputs. Use the selected
massless four-axis antiperiodic SU(2) adjoint Majorana
half-overlap, periodic fundamental links, angle zero,
trivial imposed center, original vacuum and all saturations.
Take the cutoff limit at fixed selected period first.

* [Common §1](overlap_schedule_common_dec26.md)
  **c07cdcd69795530093b3566ba10ce8640ca61923**.
* [Step (1)–(5)](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Breaking (1), (12)](overlap_schedule_breaking_dec26.md)
  **0992360b2935d173f30409d694a615f25f76e188**.
* [Fields (1)–(5)](overlap_fields_all_dimensions_dec25.md)
  **62a24320746e84e9a011578754baed6f9886bbbd**.
* [Columns (1)–(5)](overlap_schedule_columns_dec26.md)
  **0af3494e8e99bbc22130965f8848da43fbe0af50**.
* [Integration §1](overlap_order_integration_dec26.md)
  **b02b1eb09ca4622023ba5ec0ac1bf3cbfb7130e9**.
* [Marks §4](overlap_order_marks_dec26.md)
  **8f15ec7cbb92f9f578b34d0b69d17cec24aed34b**.
* [Transport (1)–(5)](overlap_microscopic_marks_transport_dec26.md)
  **286cb32a18c186b232083936c10b49cb99eee797**.
* [Hybrid (2)](overlap_original_current_hybrid_dec27.md)
  **447ccfffabbbf4103f96167ce1f398de064e2c30**.
* [Zero (1)–(6)](overlap_variation_zero_dec27.md)
  **c9fda7d43d537854df5cdb593d15ebebfc653c5a**.
* [Spin (1)–(4), §4](overlap_variation_spin_dec27.md)
  **be65098bb0d708f185babdffaf05aed11c0ffb77**.
* [Hits (1)–(7)](overlap_marginal_hits_dec27.md)
  **040b0ea1ceb9c61557941c00b36f3505e49a0d6d**.
* [Products (2)–(12)](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
* [Null (14)–(15), (19)](overlap_schedule_null_operators_dec26.md)
  **bd745e458279910f444eaa5ad59139a968b680b9**.
* [Translations (5)–(6)](overlap_schedule_translations_dec26.md)
  **5f988c639db34254db83b538ce41e709b3d2a66e**.

I learned of a related **single raw occurrence** construction
in [PR 1070, §3](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e77a1093ae724330bb64274b28efbb06504e9ad2/n1/research/overlap_adjoint_20261205/map134_scoped_research_snapshot_dec27/np-E08-original-one-raw-auxiliary-passive-contact-expansion-dec27.md),
blob **0952154c89ab404f810318eea8c49157a2d4ad27** on that
branch. I give the estimates here from the inputs on main.
The problem here is the incidence of a **centered equation**
with a measured word. In particular a hit on another
physical insertion can have a surviving spin reading even
when the free curvature coefficient vanishes.

## 1. A single external covector

Work in the source order of Transport. The external covector
$\zeta'$ runs on the actual auxiliary columns, never on the
occupied projection. It represents the derivative of a measured
word in this application. There is just one such covector for
now. We allow any even number of ordinary letters, overall
color singlet, with two moments, six normalized derivatives
and the covers, raw lists and fixed-order reserves of Transport
and Hybrid. All unmarked transfer and all active coordinates
are unchanged. Write $T_l$ for the **sum** of the linear
steps over the children from $l+1$ to $l$,
$L=L_{l+1}$, $j=J_{l+1}$ and $M_{l,n}=a_l/a_n$.
As in Breaking (1) include the finitely many constants below
before each ratio, then the fixed-ratio smallness requirements
in Step. Use these choices in the common construction.
The argument needs no modification of a fit at an observed
output or of a physical coefficient used in Products.

Here is the only leading test, denoted $P_l$. Use the regular
short list and lifted root of Columns. Set every profile equal
to its assigned constant in that frame. On the part without
ordinary slots transport the external color to the root and
take the first differential at identity in the radial potential
of a constant two-form $b$, in units $t_l$. Give $\zeta'$ an
arbitrary constant value. Sum on the short list before taking
absolute values. The result is a linear combination of
$$
             \sum_a b^a_{\mu\nu}\zeta'{}^a_\alpha
                       \qquad(\mu<\nu).                           \tag{1}
$$
The adjoint pairing is unique. There is no value reading since
an invariant adjoint vector is zero. Constant connection
directions are gradients. In particular the first possible
weight is $2+5/2=9/2$. Inserting two ordinary slots would
already give $11/2$. Use the full tensor space in (1), with
any additional numerical indices carried along.

The compact right inverse $C_l$ is the clover of Fields in
units $t_l$ with the passive coordinate at its center. Use the
unit affine-curl normalization of Fields (5), with the prescribed
intermediate indicator or the actual unmasked start. Thus
$P_l C_l=1$. The transported external slot has no $h_l$
factor. The value of the color coefficient at identity being
zero, the first reading is independent of the derivative of the
chosen transport. The affine test in the direction norm costs
one moment, and the compact support and the short cutoff are
those of Columns. Both maps have pre-ratio bounds. The same
holds with a marker for each of a fixed list of profile arguments
at that center.

**Linear estimate.** For even ordinary parity and one external
coordinate,
$$
\begin{aligned}
 \|T_l G\| &\le C_j L^{-1/2}\|G\|,\\
 P_{l+1}G=0\quad &\Longrightarrow\quad
             \|T_lG\|\le C_j L^{-3/2}\|G\|,\\
 \|L^{1/2}P_lT_lG-(t_l/t_{l+1})P_{l+1}G\|
               &\le C_j L^{-1}\|G\|.                            \tag{2}
\end{aligned}
$$
Use the profile norms of Columns (1), with at least one
derivative per position and any fixed larger orders needed
on the other arguments. A raw starting chain can use the
absolute exponential cost and signed short completion of Zero
§4 and Null (14a). Constants here and below can include both
neighboring schedule orders.

To prove (2), first use numerical arrays. For one child the
first estimate before summing is Transport (2) at $L^{-9/2}$.
In its proof the unmarked interactions, wave and path errors,
changes of tests, assigned failures and errors in the normalized
gauge row have the fixed-ratio gain $L^{-j-2}$ after delay.
A nonempty ordinary matching retains $C_j L^{-j-3}$ from its
two ends. These bounds suffice at the eligible orders, which
can start at $j\ge6$. For cover size $n^3\ge L$ spend the
spare exponential with $L^{11/2}\le (1+n)^{17}$. In particular
a short parent of a long input does not add that input to the
principal sum. On a regular short input keep the complete common
lift of Columns §2, including both the passive end and the old
and new stencils, inside the **strict** short cutoff at output.
The path halo in coarse units is bounded before the ratio by
Transport §3. Complete the flat sums with the opposite tails,
retaining the old tests with each correction. If two ordinary
ends survive, Transport (5) pays already for $L^{-11/2}$.

For the term with none, expand the gauge argument at the old
root through its affine part. In the weighted direction norm
the successive bounds are $C_j L^{-1},C_j L^{-2},C_j L^{-3}$
for constant, linear and remaining parts, by the two-difference
argument of Columns §2. This last estimate needs just the
second moment. Taylor expand the old coefficient until there
are three directions in total, counting any outer derivatives
already on it. With at least three, estimate directly at the
actual argument. Higher variations of the row have the weak
factor of Columns. For the terms at identity reduce gradients
by differentiating the rooted gauge identity. In particular the
second differential with a constant direction equals a term
from differentiating the gauge vector, with a factor $t_{l+1}$
in logarithm units. Retaining that term with the weak errors
is essential for two constant directions. With one direction
only the affine curl can still contribute above $L^{-3}$.
This uses the inner segment and complementary Gaussian estimate
of Columns. No seventh derivative or differentiation of a
decision is involved.

The flat passive kernel has absolute sum $C_jL^{-5/2}$ and
first fine difference sum $C_jL^{-7/2}$ with the second output
moment by Zero (4). In the affine term subtract its value at
the child root. Integration §1 gives separate costs for
the direction and the slot sum. The affine direction uses
$C_j L^{-2}$ in the former, with the full absolute sum
still weighted by $(1+d')^2$ for passive distance $d'$.
For $d'\le L$ the difference of kernels costs
$C_j d' L^{-7/2}$ by telescoping with comparable output
moments. For $d'>L$ the two values together cost
$C_j(1+d'/L)^2L^{-5/2}\le4C_j(1+d')^2L^{-9/2}$.
Thus the subtracted term costs at most $C_jL^{-11/2}$.
With the unchanged root column the signed coefficient is exactly
(1) on the complete lifted short list. This gives the second
line of (2) after the child count. It would not be valid to
test a separate absolute value on each placement.

For the third line first test $C_{l+1}$. The affine curvature
from the flat row has factor $L^{-2}t_l/t_{l+1}$ by the
second-line calculation of Columns (2) on a potential of
degree one. The principal multiplier differentiates also to
a constant one-form, hence a gradient. The other aliases vanish
to that order. The passive constant test gives exactly
$L^{3/2}L^{-4}$ at zero wave in every residue class by
Transport (4). The restored wave difference is one of the
delayed errors. The output test sees the entire common short
principal part. Multiply by $L^4$ and use the preceding
zero-reading estimate on $G-C_{l+1}P_{l+1}G$.
For profiles, Taylor about each input root through degree
zero. The remainder in incoming norm costs
$C_j(1+n)4/L$ by Columns (1), §3, including the higher
derivatives already in that norm. Pay $1+n$ with the spare
cover. This proves all three assertions with profiles inside
the coefficient sums. A constant spin test here is a polynomial
on a lift. It need not be globally periodic.

## 2. The matching at the microscopic level

Choose a fixed eligible lower level $r$. It does not depend on
a measurement. Define $D_N=C_N$, and, working down to $r$, put
$$
    A_l=P_l T_l D_{l+1},\qquad D_l=T_lD_{l+1} A_l^{-1},
    \qquad A_{l,n}=A_l\cdots A_{n-1},\quad A_{n,n}=1.              \tag{3}
$$
These are columns with one profile, which can be a diagonal
product test. They are linear in its constant tensor.
The maps $A_l$ use the constant test and are independent of
the profile. Translations by a parent spacing translate all
its finer descendants. The two spin transitions of a test
and external slot cancel. Thus these maps are the same at
all roots in the local frame. At the first step use the raw
cost, and at all subsequent steps the complete connected cost.

For clarity, the inverse in (3) is uniformly controlled after
removing the power of $L$. Inductively $P_{l+1}D_{l+1}=1$.
Separate the compact representative before using (2).
With an incoming column bound $K(j)$,
$$
 \begin{aligned}
  \|L^{1/2}A_l-(t_l/t_{l+1})1\|&\le C_j(1+K(j))/L,\\
  L^{1/2}\|T_lD_{l+1}\|&\le C'_j(1+K(j)/L).
 \end{aligned}
$$
Here both constants are pre-ratio. By Step §1 the link scale
$t(x)=x^{-1/2}\exp((\log\log x)^2)$ has logarithmic
derivative in $\log x$ equal to $-1/2+2\log\log x/\log x$,
negative eventually. Thus $t_{l+1}/t_l\le1$ above a fixed
lower level. Choose $K(i)$ above the raw cost and four times
the resulting compact bound for each of the two incoming
orders, then increase the pre-ratio requirements as in Columns
(5). The first error is at most $L^{-9/10}$ and the second
bound after inversion closes at $K(J_l)$. In particular
$$
      \|A_{l,n}^{-1}\|\le C_{\epsilon} M_{l,n}^{1/2+\epsilon}
                      \qquad(\epsilon>0)                          \tag{4}
$$
by Breaking (1). There is no inverse of an occupied spin map
in this argument.

Here is a useful form with forcing. Suppose the input $H_N$
and the further connected births $H_i$ at levels $r\le i<N$
have one passive slot, even ordinary parity, and
$$
          \|H_i\|\le C_\epsilon M_{0,N}^{1/2+\epsilon}
                                      M_{i,N}^{-3/2}               \tag{5}
$$
for every positive $\epsilon$. Each $H_i$ may use a joint
test in a fixed number of positions. Write $D_i c$ for $D_i$
on the common diagonal times the constant tensor $c$.
The diagonal restriction is bounded in the scaled norms by
the chain rule. Define, with $U_N=H_N$,
$$
\begin{aligned}
       b_i&=P_iU_i,\qquad Q_i=U_i-D_i b_i,\\
       U_{i-1}&=T_{i-1} Q_i+H_{i-1}\quad(i>r),\\
       c&=\sum_{i=r}^N A_{i,N}^{-1} b_i .                           \tag{6}
\end{aligned}
$$
Subtract just $C_N c$ at the start and propagate linearly with
the same births. The actual resulting array $E_i$ is
$$
              E_i=Q_i-D_i\sum_{k=r}^{i-1} A_{k,i}^{-1} b_k.         \tag{7}
$$
This follows by distributing (3) in the ordered product, or
by downward induction. In particular $P_r E_r=0$.
The norm of $Q_i$ and of $b_i$ satisfies (5) with any prescribed
loss by (2), since every step after removal gains $L^{-3/2}$,
products of the pre-ratio constants cost arbitrarily small
powers, and $1+N\le C_\epsilon M_{0,N}^\epsilon$. The backward
sum in (7) adds factors bounded by
$C M_{k,i}^{-1+\delta}$ for any fixed $0<\delta<1$ relative
to (5) at $i$. They sum geometrically. Consequently
$$
  |c|\le C_\epsilon M_{0,N}^{1/2+\epsilon},\qquad
  \|E_i\|\le C_\epsilon M_{0,N}^{1/2+\epsilon}M_{i,N}^{-3/2}.        \tag{8}
$$
The distinction between $Q_i$ and $E_i$ matters. Only $E_i$
may be used for a later physical hit after the single
microscopic subtraction. An operation on $Q_i$ alone would
lose all the backward terms of (7). This completes the
linear construction.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
