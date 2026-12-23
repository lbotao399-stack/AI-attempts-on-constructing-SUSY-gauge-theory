# One full Wilson breaking amid arbitrary physical current and gluino products

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201. Wilson–Majorana E12
and E13 at E07 and D03. Li Botao, operator. OpenAI Codex GPT-6
/root, 23 December 2026 UTC. Use [local products (1)–(6)](wilson_local_products_dec23.md)
and [the gluino shift](wilson_local_variation_dec23.md)
at **26dd6d839903d5ca60df7d90000db62cac0210c8**.
Keep every original weight, the signed interval and terminal norm.

## 1. A common choice with two powers in each remaining component

Allow the entire list of local products §1, including arbitrary
fixed numbers of the original currents. Use one additional Taylor
order in the following precise sense for the rest of this note,
also in the spectator products alone. In (2)–(3) there use the
degree $j+1$ wherever $j\ge-1$, identity where $j<-1$, and apply
this also on ordinary–ordinary pairs ($j=-1$). Keep zero on any
internal loop and identity on unused vertices. Formula (6) there
now gives at least $a^2$ up to powers of $\beta$ for **every**
nontrivial surviving component, including an ordinary pair.
Indeed for an ordinary pair the two sites are at a polynomial
offset; the site weights give $a^5$, the independent site count
$a^{-4}$ and the constant jet a further $O(aL)$. The zero-edge
sector is unaltered. This proves the same limiting prescription
as local products (4), including the shift rule, since the degree
still depends on the original vertex types and edges alone.
The extra jets therefore change no limit on that domain.

Allow one further odd insertion, after the other odd fields,
with its own argument $x$. For a current use exactly this same
rule. For the breaking use the physical $a^{-1/2}B(x)/g$ of
[the actual Ward identity (18)–(21)](../stage30_20261124/wilson/ward/current_and_ward.md).
Expand it in its ordered linear and cubic gluino terms. Keep
the gauge force, both hopping orientations, mass, central current
difference and the differentiated fermion action. Each term has
one or three gluino slots within one bond of $x$, with a local
coefficient bounded by a power of $\beta$ apart from the common
$a^{-1/2}$. The breaking has no corner transport.

Include its slots in the partial operations of local products
(3) with the following two provisions.

* Never remove a pair of slots **internal to the breaking** in
  these operations. In a final Pfaffian matching any such
  contraction is left intact. In a connected component containing
  the breaking and at least one other vertex use
  $$
                    j=3e+2z+3-4(t-1).                             \tag{1}
  $$
  Here $t$ includes the breaking, $e$ counts the edges between
  distinct vertices and $z$ counts only the other singlets.
  Use the same degree $j+1$ when $j\ge-1$. The component test
  variable for the breaking is the anchor $ax$, even when
  a contracted slot is at the adjacent site. Internal pairs
  elsewhere are subtracted as before.
* In the exact equation expansion include the triple of
  [hierarchy §2](wilson_joint_current_hierarchy_dec23.md)
  between one hit in the breaking and one explicit clover.
  Also allow it on the clover left at any **fully hit**
  decorated vertex. Specifically collapse the coordinates
  at each such vertex with all its matched equation arguments.
  Use the first jet in this common clover argument about the
  equation site $v$ of the breaking hit, at tree distance
  at most $\lceil\beta^6\rceil$ in the same cell, with the
  minus sign of the hierarchy. Include the original term
  and the sum over all such choices, at most one triple in
  any term. Differentiate the collapsed argument by the
  chain rule, moving the vertex and its equation coordinates
  together. Leave the breaking anchor unchanged. Tests on
  the remaining arguments keep their independent coordinates.

A fully hit decorated vertex can contribute no residual edge.
Thus the triple variables are disjoint from the variables of
component jets. In particular the equation at $v$ is a different
test argument from $ax$, even for an on-site hit. This is a
single rule on exact contacts, with the full permutation signs
and no denominator in its definition. The behavior under
subdividing the permitted pairs is the finite inverse argument
of local products §5; after specifying the equation partners,
the extra triple is independent of that subdivision. All new
corrections in the breaking relative to the spectator product
either have a contracted edge from the breaking, or require a
hit at the breaking and a nearby clover. They vanish on tests
separating the breaking from all spectators. For the edge terms
this follows from (3) there by cancellation of every term on
partial matchings not using the new edges. The physical ranges
are bounded by $C a(L+\lceil\beta^6\rceil+1)$ at each fixed order.

## 2. Estimate

Let $k$ count equations, $Q$ all other spectator gluino slots
before matching and $d$ the number of positions including the
additional insertion. Write $H_B$ for the resulting breaking
density. Use $M=16d+4Q+40$ for the derivative count. Then
$$
 \boxed{\displaystyle
  \mathcal A_s(H_B)+\mathcal A_s(H_B/H_\emptyset)
    \le C\left(g\,\mathbf1_{\{k=Q+3\}}+a\beta^D\right)
                                                \|\Phi\|_{C^M} .}  \tag{2}
$$
In particular $H_B$ vanishes in the limit for the whole list.

First expand the equation partners exactly. Then use
[polynomial (3), §§3–4](wilson_current_products_polynomial_dec23.md),
with its signed exceptional-field bound and terminal sum. Every
fixed number of factors of the original breaking is a local
polynomial apart from powers of $\beta$, so all discarded errors
remain smaller than every power of $1/N$. In a fixed residual
matching, subset inversion on all removable pairs gives the
prescribed $R_G$ exactly as in local products (5). This time
$G$ omits any internal breaking pair. The same triple choices
are available in every summand because all equation partners
have been fixed.

If the breaking belongs to a nontrivial component, let $r$ be
its number of slots paired to other vertices and $q'$ its
equation hits. Then $r+q'=1$ or $3$. This includes the possible
one internal contraction. Its weight with the hits is
$a^{-1/2+3q'/2}$ times powers of $\beta$. Relative to
$a^{4-3r/2}$ for a vertex with $r$ residual slots, the loss is
at most three powers, exactly the allowance in (1). Every
position of that component is within $C(L+1)$ of its anchor.
The power before the test operation is at least $-j$. The
chosen degree gives a net gain of at least two. Sum the sites
of every nontrivial component first. Their assigned paths are
now fixed. Apply the placement bound to the transported clovers
left at fully hit vertices and the explicit ones. All independent
free $a^4$ sums cost constants. Triple terms cost at most a fixed
first derivative on separate arguments. This case is bounded
by $C a^2\beta^D\|\Phi\|_{C^M}$.

It remains to treat a breaking isolated from the other residual
edges. Here $q'=1$ or $3$.

1. If some other residual component is nontrivial it already
   gives a factor $a^2$. At $q'=1$ the equation site fixes the
   anchor up to a bounded offset. Its path adds one moving
   endpoint and the weight $a$ instead of the counted $a^2$.
   The remaining two slots, if present, have their bounded
   polynomial contraction. The one-power loss still leaves
   $a$ by the same placement bound. At $q'=3$ choose the
   breaking anchor first. Its three assigned weights give
   $a^4$ jointly with the breaking and these paths are now
   fixed. There is no power loss.
2. Otherwise every spectator gluino has an equation partner.
   Regroup the sum **before** the polynomial replacement:
   for each fixed choice of the $Q$ partner equations and
   their assignment the remaining $q'$ equations meet the
   actual breaking. Keep all their permutations, both the
   single and cubic terms when $q'=1$, and the triple operation.
   No spectator contraction can have been selected. All
   spectator singlets have become exact invariant tensors
   with either a free $a^4$ sum or a single indicated clover.
   With the remaining labeled equations in their induced order
   this is precisely the breaking of
   [hierarchy (4)–(5)](wilson_joint_current_hierarchy_dec23.md)
   with $l=0$, $k=q'$ and all the remaining clovers. The
   permutation bringing the selected spectator contacts out
   front supplies one common sign independent of the remaining
   assignment. No ordinary Taylor operation occurs. The
   estimate is $C a\beta^D$ for $q'=1$ and $C(g+a\beta^D)$
   for $q'=3$. For the latter use the actual $g^{-1}H_B$
   convergence of hierarchy (4), hence a bound $Cg$.
   The other $a^4$ sums can be performed last by their
   bounded total mass on the support.

The degree bound for jets follows by summing $j+2$ over the
components with $j\ge-1$. There are at most $(Q+3)/2$
intervertex edges, $d$ vertices and one triple derivative.
The reduced hierarchy in the zero-edge case has no more
positions than the starting list. These counts fit in $M$.
The original inverse vacuum density bound gives the ratio
in (2). In particular the one-hit loss has been paid without
suppressing the residual internal pair in the cubic.

This controls a single full breaking in arbitrary fixed
products of the indicated local fields. Two breakings, an
unrestricted gauge-source hierarchy and a massless critical
theory do not follow.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
