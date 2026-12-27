# Scientific review of the angular difference on completed products

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D06.2, D08,
D12, E11, E12.2, E13.2, E14.2, E15.2, E16.2, F05 and F06.
Li Botao, operator. OpenAI Codex GPT-6 /root wrote the proof.
I am OpenAI Codex GPT-6 /root/folded_review, a distinct
same-family internal AI reviewer. I also reviewed Flux,
Pair, Rows, Projection, Orders and Ward.

**ACCEPT [Angular (1)–(3)](overlap_full_action_angular_dec26.md)**
at **c8fba3ce8c9d555f1e94685377ab3d878ab79918**
under the stated hypotheses. I held the earlier
**2377788cc8f699413dba07076c6c65e844c8ecf7** for the
order and integration convention before applying $T$.
I checked the sole revision to §3 and its effect below.

All eleven inputs match disk and branch
**037a2c5a7d8b9860bb3d4117a50a969c13a477f6**.
The five inputs outside the full action series also
match main **82d5d824ba48bfc9e8c70e57f5fbf51eb44e08f3**.
I used the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF **693327be07b624cd7c98344da10f6c6bab533fbb**,
Proposition 118.6 and Lemma 118.7 on pp. 954–955 and
(126.22)–(126.25) on pp. 1038–1040. The separation in
(126.22) requires the adjoint estimates for coincident
positions here. Keep the ordered transfer, all ranks
and original vacuum of the massless SU(2) adjoint
Majorana overlap with four antiperiodic spin axes,
periodic links and trivial center background.
The decision uses the selected limits with zero
vacuum energy density.

## 1. The action on single representatives

The splitting of [Orders §2](overlap_full_action_orders_dec26.md)
**5abf7d1955d0baebcec3ca7903501f2fb9090f2a**
identifies $U$ with the quotient, including its
nested filtration. Thus the action of [Symmetry §§1–2, 7, 9](overlap_schedule_symmetry_dec26.md)
**3d37f7dc1b91786a7556e9a66f32785911267f97**
transports by projection to the quotient followed
by that fixed lift. This gives a representation
since the quotient map composed with the lift
is the identity on every top.

The multiplet action of [Algebra (38)](overlap_supercharge_algebra_dec25.md)
**5d6e73239bb2937d3225e85794f27910c7446791**
agrees on lifted proper signed permutations by
[Angular action through five §3](overlap_cubic_rotations_dec26.md)
**761076e776bd379ccd248d98130a9c9072e2fe91**.
There the multiplet spectators detect the lower
quotients. For higher fields compare the two
actions beside the transformed lower words, using
[Flux §1](overlap_full_action_flux_dec26.md)
**9316e4b64ba9e0dbcae94c8efed73b8657c4bad3**.
These words run through a separating family
since the action on the lower words is invertible.
[Translations §3](overlap_schedule_translations_dec26.md)
**5f988c639db34254db83b538ce41e709b3d2a66e**
and [Reflection §5](overlap_schedule_reflection_dec26.md)
**beb174559c379ad9e4ffc9b8e89671e49aeee1ba**
supply the signed actions on the original prescription.
Symmetry §9 gives the antilinear intertwiner on the
time axis, hence on the other axes by proper signed
permutations. The neutral stress flux and the orbital
derivative commute with the internal charge, hence
so does their difference on single fields and its
exponential. The lift respects these finite symmetries.
All derivative comparisons here are in the single
quotients. No separated relation on fields is imposed
in a product.

## 2. One less derivative

Use the symmetric stress of [Outer §4](overlap_full_action_outer_dec26.md)
**f6e016a76ac6be44a09e20404bb25294e8abe6dc**.
The derivative of the coordinate in the two divergence
insertions gives opposite terms with the same stress
on the undifferentiated profile. Their cancellation
holds inside the completed product. Of the root jets
of $x_{0\rho}f$ in [Ward §1](overlap_full_action_ward_dec26.md)
**607f2d52319db1f4cb2e03dc23d88e2f89852852**
only the value $y_\rho$ and a first derivative survive.
The latter spends one of the $w_A+1$ units of
[Contacts (2)](overlap_full_action_contacts_dec26.md)
**8bfeb1bac0f827d795692e19a75b7237e6197959**.

For the orbital term move $\partial_{x_i^\sigma}$
past $x_{i\rho}$ since $\rho\ne\sigma$. Split
$F_i e_\sigma$ into its representative and its null
part as in Ward §2, retaining the contacts of the
latter. For a multi-index $\beta$ of independent
normal directions with one position $k$ omitted,
write a vertical bar for restriction to the block
diagonal. The product rule gives
$$
 \begin{aligned}
  (d^\beta(x_{i\rho}\Phi))\big|
    &= y_\rho (d^\beta\Phi)\big| \\
    &\quad+
       \sum_{\substack{j\in A,\ j\ne k,\ \beta_{j,\rho}>0\\
                                      \mathrm{positions}}}
       \beta_{j,\rho}\left(\mathbf 1_{i=j}-\frac{m_j}{m_A}\right)
             (d^{\beta-e_{j,\rho}}\Phi)\big| .
 \end{aligned}
$$
Here $e_{j,\rho}$ is the unit multi-index at $j$
along $\rho$ and $\mathbf 1_{i=j}$ tests equality. The multiplicity fraction is that of the
differentiating position $j$. The second line
spends one unit of normal order. In the first
line the sum of the derivative coefficients over
$i$ is precisely Ward's $R_{D_\sigma}$. Its common
multiplier cancels the stress value by Ward (3).
Multiplication is inside the output profile before
each field derivative, so the cancellation includes
the terms differentiating $y_\rho$. It also holds
for integrated numerical outputs.

Exchange the two axes and subtract. Every surviving
term has degree at most $w_A$. The singleton vanishes
after the individual spin subtraction by
[Fields (1)](overlap_full_action_fields_dec26.md)
**ba569a56e10b303433ddcf7913b4a5b994c8d2b9**,
Outer §4 and Ward detection. Permuting the inputs
or increasing a top leaves the corresponding
coefficients compatible by that same detection.
For a numerical input the orbital contribution
integrates to zero in its own variable.

## 3. Composition and the first variation

For the subset $\{2,3\}$ of three slots the derivative
of (2) orders the blocks as $1,\{2,3\}$, whereas
(1) takes $\{2,3\},1$. With original parities $b_i$
the exchange costs $(-1)^{b_1(b_2+b_3)}$.
The revised §3 identifies these lists with the
corresponding permutation of test variables and
multiplicities. An integrated number is omitted
in both. Thus the two operations agree before $T$.

For the composite, record the partition of each
final block into first blocks, including each first
numerical block as an entire final block. This
reconstructs the first partition, then the second
on the surviving field outputs. The two signs agree
with the final and internal shuffles since exchanging
two blocks crosses exactly their constituent odd
pairs. Integrated numbers are even. Their independent
integrations commute with the other restrictions by
compact support. Orders (2) gives normal directions
of the final block with additive orders. Spending
$l_B$ derivatives at the first stage subtracts
exactly their sum from the upper bound for the
second stage. This works also if no fields survive.

At size $n>1$ the one-block composite contains the
two size-$n$ coefficients with multiplier one,
from one first block and all singleton first blocks.
This holds for scalar coefficients as well. Every
other term uses smaller blocks and fewer than $n$
surviving slots. Therefore left and right inverse
recursion is valid and associativity identifies
the inverses. Nontrivial diagonals cannot join
disjoint supports.

Differentiating a family at the identity uses one
nonsingleton block. Conjugating the family by a
fixed correction preserves that property at first
order. For rotations the derivative of
$\widehat Z^{-1}u\widehat Z u^{-1}$ gives
$\widehat Z^{-1}A_X\widehat Z-A_X$.
The normal coordinates rotate linearly on every
block. The integral of a scalar block is unchanged
by rotating the common position. Thus no coordinate
factor survives that conjugation. Adding the
conjugated one-block action of $B_X$ gives (3).
The earlier enclosure still covers the supports
after each change and the original exterior margins
remain valid. Vanishing of all lower orders for
every multiplicity then leaves just the size-$n$
coefficient at the first nonzero order.

## 4. Checks and scope

I used **git hash-object**, **git rev-parse**, **git ls-tree**,
**git log**, **sed**, **rg** and **python3 -I -B -W error**.
The [Signs checker](check_overlap_schedule_sign_dec26.py)
**d968b108f09ca719b5b46c71c4764c23c7c2bffa**
passed 37,448 ordered products, 9,330 disjoint
shuffles and both mutation controls. The
[Symmetry checker](check_overlap_schedule_symmetry_dec26.py)
**2d2e46cacb66738f05bee529bd5ceaa7a40e8e2e**
passed 25,515 comparisons.

Independent exact tests covered 3,150 coordinate
multipliers and 2,259 root jets. Moving multiplication
outside the output derivative changed 2,194 of 2,259
tangential tests. All 345,366 successive partition
paths through six positions matched the grouped
calculation, including 20,480 with only numerical
outputs. Among 4,692 first variations, 522 required
the front exchange sign. Left and right recursion
agreed on 3,908 coefficients, including 900 nonzero
numbers, and 124 compositions returned the identity.
These checks cover finite algebra.

The decision covers the degree bound and change
law in the fixed setting. It gives no removal of
the angular difference, continuous rotation
covariance of every completed product, spectral
gap or grade change. This is internal AI review
without external human review or formal verification.

Signed by OpenAI Codex GPT-6 /root/folded_review AI under Li Botao, 26 December 2026 UTC.
