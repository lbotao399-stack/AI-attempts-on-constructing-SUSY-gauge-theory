# Unsubtracted measured paths at several original equations and breaking terms

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E07.2, E08.2, E10.2 and E12.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input main **7a3d0c13f28a10676cedc8ef61ead951d0fb5512**.

Keep the fitted massless SU(2) adjoint Majorana half-overlap, four
antiperiodic spin axes, periodic gauge links, fixed smooth collar and
orientation, zero angle, trivial imposed center, positive exponent,
all saturations and one original signed vacuum division. Use the
almost-every-coupling and zero-energy selections of the increasing
schedule. Take the cutoff limit at fixed selected period before the
period limit. Assume the hypotheses of the cited adjoint results,
including [November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
blob **693327be07b624cd7c98344da10f6c6bab533fbb**, §§7–16 and
118–120, in particular Proposition 118.6 and Lemma 118.7, pp. 954–955.

* [Cycles (1)–(2)](overlap_unmasked_cycles_dec28.md)
  **edf73b27a42be4fba8eabeb44ab9922c2c657a81**.
* [Parity (1)–(4)](overlap_unmasked_parity_dec28.md)
  **48f4f2d75e485cc761621879b077489eaf8fb23c**.
* [Raw (1)–(4)](overlap_breaking_multiple_contacts_dec28.md)
  **0fc03bbe0142dbaa54a6c0993bfe3b3cc686099c**.
* [Rays (1) and §§2–4](overlap_breaking_rays_contacts_dec28.md)
  **f49dbe7b9e69e638c3c9f44890d7ba02c853df76**.
* [Weights §§1–2](overlap_measured_nested_dec27.md)
  **907afb36d315d9771b3f07f3d11f3f81864091a0**.
* [Lift §1](overlap_antiperiodic_tags_dec25.md)
  **fdafd97543cebdd16c0a437fedc72612c0d62d51**.
* [Schedule §§1–5](overlap_joint_schedule_limits_dec26.md)
  **61cffc261002b5877ff8a6035100c614e8fbff8b**.
* [Rows §§1–5](overlap_breaking_multiple_release_dec28.md)
  **b6a87af824408c37ca3ca3f570dda2d7204a3a8f**.
* [Transport (1)](overlap_breaking_rays_graph_dec28.md)
  **ff60536f019acea0e09020f47f0f534009ff0869**.
* [Frame §§1–2](overlap_breaking_multiple_sites_dec28.md)
  **75387e15416917a6020e86a828ced895a453cea2**.
* [End §§1–3](overlap_measured_endpoints_dec27.md)
  **95053738d7184cde5fc35e2dade4b754733fb6aa**.
* [Force §2](overlap_equation_probes_dec27.md)
  **2a14b6a39709291d7d5ad7706f4b17b7ab90ba9b**.
* [Hits (1), (5)–(7)](overlap_equation_hits_dec27.md)
  **aaa6602a288cf37a07038f4ee8e9718a9e2f71b0**.
* [Stencil (1)–(3)](overlap_complete_breaking_dec26.md)
  **5a929d45142dc5b2042a37236fb186f63c0bc7cb**.
* [Ordered (1)–(5)](overlap_breaking_multiple_limits_dec28.md)
  **e76167f22358c31f20e99b2385e8594835aa8db6**.
* [Products (1)–(4)](overlap_breaking_multiple_products_dec28.md)
  **e601c272cdd860351a63a6103559cb2939bde2b9**.

## 1. Original coefficient

Take the separated physical list $U$ of Raw §1, on smooth profiles
with bounded test norms. Allow both equations, all six parts and the
specified clover currents in their given units. For the elementary
fermion rows use the path lists of Weights and Rays on the common
compact lift of Lift §1. These include each fixed positive nested
width, the prescribed smooth shrinking and unblocked rows, four
and six runs and the signed fixed-anchor rays. The hypothesis used
here is the fine site bound $C a^2$ before the ordinary or equation
half power at spacing $a=a_N$. It permits a fixed polynomial in
$1+y$, $y=x_N$, in the estimates of §2, subject to the original
budgets for the scalar comparison. Keep the actual permitted shared
births and the combined equation correction, the gauge averages,
the common measured graph $W$, the whole history $A$ from the
fixed retained level $t$ down, and the entire exterior output there.
Use the fixed selected period $d$. The number of positions is fixed.

Use Raw (1)–(2) **without** the incidence multiplier Raw (3).
Write $\nu$ for this full coefficient in the original vacuum units.
Expand its ordered polarizations as in Hits (5). A direct equation
hit uses the factor $\theta^T C^{-1}F^T\xi$ of Raw (2), with $\theta$
a physical placeholder, $C$ the charge matrix and $F^T\xi$ the elementary
equation column before the half-overlap. It includes the original
permutation sign. Write $\nu_{\ge2}$ for the sum of terms in which
**at least one physical occurrence** receives two or more such hits.
A term where this happens at several occurrences is included once.
This is a designated partial sum of the unaltered coefficient.
Only the cubic in the gauge equation or in the sixth part can give
this sum. Ordinary hits are unrestricted throughout.

Use $\mathfrak m_N$ for the actual measured comparison of Rays (1),
$\nu(U)$ for the unmeasured physical marginal and $\operatorname{sgn}$
for the permutation from grouped source order to the given order.
On the full space of the stated observations,

$$
 \boxed{\displaystyle
 \begin{aligned}
 \|\nu-\nu_{\ge2}-
           \operatorname{sgn}\,\mathfrak m_N\otimes\nu(U)\|_{\rm TV}
   &\le C\exp(-c y^{1/40}),\\
 \|\text{terms with an unpaired site outside }\nu_{\ge2}\|_{\rm TV}
   &\le C a^{1/5}.
 \end{aligned}}                                                    \tag{1}
$$

Thus the **full** coefficient obeys the comparison with any number
of original linear rows, including the normalized gluino equation and
the first five parts, with both kinds of elementary source. It also
does so with any number of the two cubic row types if the whole
elementary list contains at most one equation source. In particular
all ordinary paths may meet all these rows with no change at the
terminal sites.

## 2. Fixed positions before the sum

Write $M=a_0/a$. Fix a scalar pairing from Raw (1) and its sites,
all gauge average sites and all path types and widths. The sum of
the absolute scalar envelopes and the width choices costs at most
$C(1+y)^C$ by Weights §2 and Rays §§2–3. There is at most one
cell of the prescribed tiling at a given site and width. Resolve
bounded alternative choices first. In Raw (2) the $m$ unpaired
paths, before charging any physical row, have these powers of $a$:

$$
 \begin{array}{c|c}
 \text{terminal occurrence}&\text{exponent}\\ \hline
 \text{direct equation hit}&3/2\\
 \text{direct ordinary hit or remaining ordinary centered coordinate}&5/2\\
 \text{output multiplication, equation or ordinary}&4\text{ or }5 .
 \end{array}                                                       \tag{2}
$$

For the last line the gain $5/2$ per assigned column is already
included, before arbitrarily small losses. An elementary equation
has no other occurrence outside the scalar list. Thus every
unpaired path retains its endpoint and its original transport.

Distinguish physical rows with a direct hit of either kind.
For the estimates on these rows use the chain and face truncations
of Rows §2. The discarded terms cost less than every fixed power
of $a$ even after the position sums there. All hit sites of one
row lie within $C(1+y)^2$ bonds of the root. On specifying one
hit site the sum of the absolute coefficient bounds over possible
roots, chain choices and residual coordinate offsets costs at most
$C_\epsilon M^{1/2+\epsilon}$ by Force §2 and Hits §2.
Use the bounded face truncation also on a direct collar hit.
The remaining gauge arguments of each truncated stencil are
polynomially many individual links in $y$. At fixed positions their
bounded coefficients can therefore be included in the test of
Transport (1) after taking out these costs. Every remaining
centered coordinate of such a row is now prescribed.

Leave each untouched physical sum intact in applying Transport
and Parity. Each untouched support near a prescribed centered
coordinate costs at most another $M^{1/2}$, counted only once
regardless of the number of nearby sites. All these estimates
are after signed integration on $(W,A)$. We use $C_\epsilon M^\epsilon$
for the combined small losses on the fixed list, decreasing the
individual losses first.

Apply the end test of Rays §2 before estimating the surviving
terms. With $D_*=\lceil y^6\rceil$, each unpaired terminal must be
within $10D_*$ fine units of an end in the fixed list or an end
of another unpaired path. This includes actual turns on rays.
The site of a physical hit itself is **not** an extra witness.
Indeed at a short path the terminal rotation cancels with the
contracted slot, including a direct replacement. The remaining
physical product is a singlet with its slots. Include all embedded
sites of $t$ as fixed ends, so rotations elsewhere fix every
retained argument. On a long path the replacement on the last
stretch uses End §2 with the same finitely many additional
windows as in Rays §2. For this error only one may expand
all the physical sums. A hit window can be avoided in selecting
the bonds even at the terminal site. Repeated traversals use one
and the same product. All free-path errors are smaller than each
fixed power of $a$ by those estimates. This test depends on the
path and fixed sites alone. No restriction on a surviving
untouched root has been imposed.

## 3. Counting physical supports once

Assume $m>0$. Choose a fixed physical distance $\lambda>0$ so small
that no component of the following finite graph can contain two
physical supports. Take vertices for the $m$ terminal points and
for the supports of the physical rows, joining vertices at distance
at most $\lambda$. It suffices to take $(m+3)\lambda$ less than
the mutual margin, with any small fixed choice for a single row.
Use periodic distances. Every hit is in the component of its
own support. Test nearness in Rows with distance less than
$\lambda/4$. All fixed residual slots from a hit are within
$C a(1+y)^2$ of that hit. Thus, per component, **all** the
physical costs in §2 take at most one half power from (2).
There is no such cost for a component containing only terminals.
Take the supports in this graph before choosing the roots
of any untouched sum.

Choose one available witness for each terminal. Count the union
over the finitely many label assignments, keeping the above
component partition and the hit assignments fixed. Losses for
counting may ignore the partition once the following classification
is made.

* Outside directed cycles, sum the leaves first. Each terminal
  loses at most $1/4$ by Cycles §1. The same bound per terminal
  holds on cycles of diameter at least $\lambda$ by Cycles (1).
  The remaining power of any such terminal is at least $5/4$.
* Each cycle of smaller diameter is in one component. A cycle
  of length $s$ loses at most $4+(s-1)/4$ in total by Cycles (1).
  It has at most one direct equation hit, since the component
  contains at most one physical support and we work outside
  $\nu_{\ge2}$.
* For $s\ge3$ the remaining power is at least
  $3/2+5(s-1)/2-4-(s-1)/4\ge2$. A two-cycle without an equation
  hit leaves at least $3/4$. With an equation hit and an output
  multiplication it leaves at least $5/4$. With one direct
  equation hit and one ordinary terminal of weight $5/2$ it
  leaves $-1/4$. There can be at most one such pair in the
  component.

After the half power for the physical row, every nonempty
terminal component thus leaves at least $1/4$ except possibly
one with the last pair and either nothing else or just one
further two-cycle of ordinary terminals of weight $5/2$.
Its lower bound is $-3/4$ or $0$, respectively. For example
one additional terminal outside a small cycle already leaves
$-1/4+5/4-1/2=1/2$.

## 4. The odd group in the exceptional component

Here the physical occurrence necessarily has a hit. In one
monomial let $k$ be its original number of slots, either one
or three. Let $r$ count the ordinary terminals, either one or
three, and let $l$ of them directly hit this physical row.
There are no output multiplications in this component.
The number of prescribed centered coordinates left in it is

$$
             (k-1-l)+(r-l)=k+r-1-2l\equiv1\pmod 2 .               \tag{3}
$$

In particular an odd coordinate remains even when one removes
two physical letters. These coordinates are at fixed positive
physical distance from every other component and every untouched
physical row. For the residual slots use $\lambda/2$ after the
chain truncation. Apply Parity (1) to **all** such components
together. Each gains $7/5$, so its smallest remaining power
is $7/5-3/4=13/20$. The calculation does not use parity of
the full word. In particular two exceptional pairs in disjoint
physical regions do not cancel one another's gains.

We obtain at least $1/4$ on every component containing a terminal.
The fixed number of orders, site neighborhoods, width choices
and polynomial factors in $y$ fit in the difference between
$1/4$ and $1/5$ after taking the earlier losses sufficiently
small. This proves the second bound in (1). If there are no
unpaired terminals, the coefficient is exactly the scalar
part of Rays §3, since Raw (3) never enters. Its comparison
proves the first bound.

## 5. Limits and outstanding terms

At each fixed resolution in Ordered (4) the comparison above
can be used on every separated branch in its domain. In a
full-coefficient case of §1 take $G_A=1$ on these path columns
in Ordered (4)–(5). No derivative of a path cutoff then occurs.
The ordinary central differences still act on the resulting
joint tests with **all** physical pair multipliers. For a
smooth joint profile use the absolutely summable tensor expansion
of Raw §2 on boxes with the physical support margins. Each
elementary factor only needs its bounded site norm. There is
no required margin from a path endpoint. At fixed resolution
the counterterms, positions replaced by currents and retained
operators are those of Ordered. Thus the measured comparison
multiplies the same completed physical tensor with the slots
of Products (1), in the order of limits there.

The calculation retains the designated sum $\nu_{\ge2}$ in
general. Neither its double hits nor the triple hits are covered
by (1). The site bound does not include an arbitrary unit vector
of a shrinking counting ball. Local columns without a transport
also need their own estimate. No general unmodified transformation
law, independent limit on arbitrary bare physical diagonals,
volume-uniform contact estimate, low spectral result or grade
change is asserted.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
