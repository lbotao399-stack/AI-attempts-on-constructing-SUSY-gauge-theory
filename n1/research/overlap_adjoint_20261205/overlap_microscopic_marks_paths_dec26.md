# Counting measured paths when an equation hits the original clover current

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E13.2, with E07.2 and E12.2 inputs.
Li Botao, operator. OpenAI Codex GPT-6 /root, 26 December 2026 UTC.
Input main **b62ef8e5cb30162575d963b79cdc50c22c298c0d**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Use Proposition 118.6 and Lemma 118.7, pp. 954–955,
with the conditional estimate of Passage and the **measured**
paths of Blocking. The result is on that actual adjoint
history under the stated inputs.

* [Blocking §§1–3](uv20_exact_blocking.md)
  **f1c9be16f985bef85869c7c86f04981537aa3ca4**.
* [Passage (1)–(7)](overlap_microscopic_marks_passage_dec26.md)
  **a77fcfe5a7fd0940fa4e20453389234f87b0aa31**.
* [Graph (1)–(3)](overlap_microscopic_marks_graph_dec26.md)
  **634e9b24acb79b9589793c1cc9b97306c9a27d8e**.
* [Ordinary §§3–4](overlap_joint_schedule_ordinary_dec26.md)
  **661f48fbbcb25b807c71b6268f17e5e6370aefa1**.
* [Sewing §§1–3](overlap_joint_schedule_sewing_dec26.md)
  **599d8226d8e7f5990d673531c3631825515b9c8b**.
* [Joint §§1–3](overlap_joint_schedule_limits_dec26.md)
  **61cffc261002b5877ff8a6035100c614e8fbff8b**.
* [Table §§1–2](overlap_joint_schedule_table_dec26.md)
  **e740066ac9bbe1c41b68ec70286c9397fefc5486**.
* [Family (1)](overlap_mixed_family_dec25.md)
  **5f0685ba0bccbb970885783c60819db6a08d3579**.
* [Contacts (1)](overlap_joint_schedule_contacts_dec26.md)
  **24bc7c181e95df09246f538a18e4f703027665f6**.
* [Insertions (1)–(2)](overlap_division_insertions_dec24.md)
  **580320f6fd4bbbce6466c0472710532b7ed59b82**.

## 1. Endpoint estimate

Keep the physical period $d$, spacing $a=a_N$,
inverse-coupling parameter $y=x_N$ and
$D_*=\lceil a^{-1/20}\rceil$ of Passage.
Work with $m\ge1$ paths of the actual rows at
fixed positive ternary widths of Joint §1.
The number $m$, widths and cells are fixed.
Take each endpoint $z_i$ at a microscopic site
in the cell of its row. Its path from the
lower corner $o_i$ is the concatenation of
the increasing tree runs of Blocking §3
read outwards. It is monotone in the four
coordinates of the common fundamental cube.
Reading it in reverse uses the inverse
transport, with the same set of bonds.
The statement counts positions with their
multiplicities even at a repeated cell or site.
We allow a further fixed bond set at each cutoff,
independent of the $z_i$, contained in a union
of at most $C(1+y)^C$ walks of total length
at most $C(1+y)^C/a$. Denote their set of
vertices including endpoints by $E$. This
includes the measured grid used in Graph
and all the fixed polygons, with any finite
set of additional grid connectors of the
given widths. Indeed on the grid of side $h$
in Sewing §1 there are $4(d/(ah))^4$ edges
of length $h$, and $1/(ah)\le y^3$. Each
polygon has a bounded number of representatives
and its tick path and corrections have length
$O_d(1/a)$ by the construction in Graph §3.

Use lattice maximum distance in the **ordinary
cube**, without wraparound, to other paths
and corners. For $E$ use the union of the
actual representatives of its vertices in
this cube, including both ends of a seam
edge with their periodic representatives.
Enlarging this set to include neighboring
period translates also works.

To each path attach a weight $a^{\alpha_i}$,
where $\alpha_i\ge5/2$ except for distinguished
paths of weight $a^2$. For the latter require
the endpoints to lie in pairwise disjoint
supports separated by periodic physical
distance at least $\ell>0$. Other endpoints
may lie anywhere, including at a distinguished
one. Say a path is available if it has length
at least $10D_*$ and its endpoint is farther
than $10D_*$ from $E$ and from every other
path including their endpoints. It then has
a monotone stretch of length $D_*$ meeting
none of the other paths or the prescribed
bonds, by going between $D_*$ and $2D_*$
steps back from the endpoint. Every bond
of this stretch is used once on the path.

The following is a counting bound alone:
$$
 \boxed{\displaystyle
 \sum_{\substack{z_1,\ldots,z_m\\\mathrm{no\ available\ path}}}
            \prod_{\substack{1\le i\le m\\\mathrm{paths}}}a^{\alpha_i}
 \ \le\ C(1+y)^{C_m} a^{3m/20}.}                                   \tag{1}
$$
If there are no distinguished paths the exponent
can be $2m/5$. In the presence of distinguished
paths the exponent **for the whole sum** can
always be taken at least $3/10$, also at $m=1$.

## 2. Paths pointing back to one another

For each path make one record witnessing the
failure of availability. Record short length,
proximity to $E$, or an arrow $i\to j$ to a
different path it approaches at $z_i$. There
are at most $(2+m)^m$ systems. Once $z_j$ is
fixed, an arrow permits at most $C_d D_*^3/a$
values of $z_i$. Indeed a walk of length at
most $4d/a$ can be covered with at most
$1+4d/(aD_*)$ boxes of radius $2D_*$, by
cutting after every $D_*$ steps. Enlarge
these boxes by $10D_*$. For proximity to
$E$ the same bound has an extra polynomial
in $1+y$. A short path costs only $C D_*^4$
choices. Sum first over vertices without
incoming arrows, deleting them successively.
This includes all terminal records. The
power gained per deleted path, apart from
the polynomial, is at least
$$
                   \alpha_i-1-3/20\ge17/20 .                       \tag{2}
$$

The vertices left are disjoint directed
cycles. For a cycle of length $l\ge2$ use
the **same coordinate order on sites** for
all its rows. In each coordinate $\mu$,
an arrow implies
$$
                   (z_i)_\mu\le (z_j)_\mu+10D_* .
$$
Indeed the site of approach on the $j$th
path is coordinatewise at most its endpoint.
Going around the cycle in both comparisons
gives maximum distance at most $10lD_*$
between any two of its endpoints. Thus
at most one can be distinguished, for
all sufficiently large cutoffs since
$a D_*\to0$. There are at most
$(d/a)^4 (C_m D_*^4)^{l-1}$ choices.
The exponent left on this cycle is at least
$$
 \begin{aligned}
 \tfrac52 l-\tfrac12-4-(l-1)/5
             &=\tfrac{23}{10}l-\tfrac{43}{10}
               \ \ge\ \tfrac3{20}l .
 \end{aligned}                                                      \tag{3}
$$
With no distinguished endpoint on the cycle
add $1/2$ to this lower bound to obtain at
least $2l/5$. The two-cycle with a single
distinguished vertex gives $3/10$ exactly.
At $m=1$ only (2) is needed. Together these
bounds prove (1). The coordinates in this
argument are site labels, with no tensor
index summation. All elementary paths lie
in nonwrapping fundamental cells before
any reversal. The disjointness used for
the available stretch is bond disjointness.
Passage may choose its own excluded balls
in the periodic metric on that stretch.

Simply deleting one arrow on a two-cycle
would give only three transverse constraints
on one endpoint. In the distinguished case
that bound would leave the power
$2+5/2-4-1-3/20=-13/20$. The fourth
constraint in (3) is needed.

## 3. Use on a signed integral

Suppose a coefficient on the measured variables
of Graph is a sum over the positions above.
After removing the weights $a^{\alpha_i}$
each summand uses one adjoint transport
along each path, in the indicated order,
with the following properties.

1. On the configuration of endpoint sites
   the variation after retaining the measured
   variables is at most $C_\epsilon a^{-\epsilon}$
   for every $\epsilon>0$.
2. Before this projection the remaining factors
   outside the transports and the walks of $E$
   have an expansion of Graph (2), with
   uniformly bounded count of microscopic slots
   and windows and cost $C a^{-K}$ for some
   fixed $K$. Bounded functions of the products
   on $E$ and the fixed auxiliary arguments
   are allowed. Each path occurs linearly
   in entries of its adjoint transport.

Then the variation of the sum is at most
$$
                       C a^{1/4}.                                 \tag{4}
$$
In fact for the configurations of (1) take
$\epsilon=1/40$ in the first property and
absorb the polynomial in (1) with another
$1/40$. For each other configuration choose
one available path by positions alone. Expand
only here by the second property. Use Passage (1)
on its fundamental product with power $K+4m+1$
and the exclusions of that term. The remaining
walks do not use a selected bond. The Haar
mean of a single adjoint matrix entry is zero,
since the adjoint has no invariant vector.
Thus the contribution at the given positions
costs at most $C a^{4m+1}$, even dropping the
weights. The sum over at most $(d/a)^{4m}$
tuples suffices. This proves (4) as a measure
estimate against arbitrary jointly measurable
bounded tests on the measured and auxiliary
variables. The first property can be checked
before projection. The second uses a signed
integral, so (4) is not a bound on variation
before integration over the selected bonds.

At a fixed positive width $u=ab$, the site
coefficient of the ordinary mean in Family (1)
is $u^{5/2}b^{-5/2}=a^{5/2}$. The one of the
equation before the overlap is
$u^{3/2}b^{1/2}b^{-2}=a^{3/2}$. Thus an
equation contact with a clover row of site
size $a^{1/2}$ up to subpower losses gives
precisely the distinguished weight here.
The corresponding ordinary contact gives
$a^3$. In this use a clover row can supply
only one distinguished endpoint. The
two equations in the same coefficient can
use two different clover rows. Condition
(3) then requires separation between those
rows. No claim about coincident current
contacts follows from this count.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
