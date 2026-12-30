# A recursive weight on generated exceptional entries

Use [energy](energy.md). For $1\le p<2$, a recorded assigned set
$D$, parameter $u$ of its scale and $\tau=\tau(u)$ put
$$
 B_p(D;U)=\tfrac14\sum_{v\in D}
                  \sum_{f\ni v,\ r_f>\tau}r_f^p,\qquad
 Q_p(D;U)=u\tau^{2-p}B_p(D;U).                                  \tag{7}
$$
In the exceptional **value** norm take the supremum of
$e^{a Q_p}$ times the old tested quantity, keeping each assigned
set. Here $a>0$ is small and fixed. The weight measures a cost
of the actual field in the majorant. The coefficient is unchanged.

## 1. Simultaneous estimate before integration

Use all seed products of one integrated connected term.
Let $M=\sum_P m_P$, $Z_*=\sum_P U_P$ as in (1).
Let $D$ be its output assignment and $D_i$ the original assigned
sets of **all** its selected incoming exceptional entries.
Take the input parameter $y=x_{s+1}$ and the output $x_s$.
At each nonzero evaluation,
$$
 Q_p(D;V)
 \le C_{L,p}\big(S^2 M+y\sum_P J_P\big)
          +\theta\sum_i Q_p(D_i;U),\qquad
          \theta=C_{J,p} L^{2p-4}.                               \tag{8}
$$
The constant in $\theta$ is fixed before $L$. Its subscript $J$
is N’s fixed smoothing index, independent of the cutoff depth. For an implementation
already choosing $L$, the recursive assertion uses $\theta\le1/2$.
The one-step linear-chord estimate (2) needs no inherited
weight or extra constraint on $\theta$.

Fix a failed output face $q$ of $D$. Its corners belong to one
product. All fine faces in $\mathrm{Box}(q)$ of (3) have their
vertices, projected by cell, within the $300b$ test region.
At a vertex of such a face with $r_f>t$ there are two possibilities.

* Outside every selected incoming support, the compulsory (11.1)
  would vanish since the vertex is a fine flag.
* Inside a selected support the literal predicate on that support
  requires that vertex to be assigned. Suppression of (11.1) keeps
  this query, so the support is joined to this very product.

Every such $f$ occurs with total coefficient one in
$\sum_i B_p(D_i;U)$. The original supports are disjoint.
The statement needs no coverage beyond the queried neighborhoods.
It remains true if the same $K$ participates at separated products.
Charge that $K$ **once**, after summing the demands from all boxes.
The fine partition and noise tests also hold there by N pp. 134–138,
A/integrand 214–226. Use actual $U$ on these stencils.
An independently clipped reference cannot replace it in (3).

There are at most $6M$ relevant output faces by positive origins.
In (3) the omitted summands $r_f\le t$ and $n_e\le2W_0 t$ total
at most $C_L t$ per face. Raise the three positive parts to
power $p$ with factor $3^{p-1}$. The large noise part summed
over $q$ costs $C_p\sum_{P,e\in N_P} n_e^p$ by the four edges
and bounded reuse. For the large fine part use
$$
 (C_J L^{-2})^p
       \Big(\sum_{\mathrm{Box}(q),\,r_f>t} r_f\Big)^p
 \le (C_J L^{-2})^p(C'_J L^4)^{p-1}
       \sum_{\mathrm{Box}(q),\,r_f>t} r_f^p .                       \tag{9}
$$
The box overlap costs another $C''_J$. Multiply by
$x_s(t')^{2-p}\le 2 y t^{2-p}$. The omitted part costs $C_{L,p} S^2M$.
Large noise satisfies $t^{2-p}n_e^p\le n_e^2$ for $W_0\ge1$.
This proves (8) with the stated pre-$L$ dependence. At $p=2$
the factor of $L$ disappears. This comparison does not prove
contraction there.

Choose $a C_{L,p}<c_L/8$ with $c_L$ from (2). Writing $k_i$
for the incoming weighted majorant we have at evaluation
$$
 e^{a Q_p(D;V)}
 \prod_P|\mathcal B_P|\,\prod_i |K_i|
 \le e^{-7 c_L Z_*/8}
      e^{-a(1-\theta)\sum_i Q_p(D_i;U)}\prod_i k_i .              \tag{10}
$$
Use this before taking any regular marginal or discarding any
suppression query. For a flagged result only values are needed.
For an unforced derivative the left tilt is one, and the hard
$K_i$ are held. One can simply discard all input tilts on unforced
derivatives. The conclusion is in the summed hit of weighted
suprema. For an arbitrary supplied $K$ with the unweighted norm
only, replace $a Q_p$ on the left by $a\sqrt y S\sum_P T_P$
and omit the inherited exponential on the right by (2).

## 2. Initialization and passage through changes

At startup set $y=x_J$, $t=\tau_J$ and use no noise. For a group
of $m$ assigned flags put $T_2=B_2(D;U)$. By A/startup 103–158,
216–342 the residual price on $r_f>t$ is
$r_f^2/2-b_f t r_f\ge3r_f^2/8$. A failed relaxed selector at a
good face leaves nonnegative direct price. On the lift the
oriented sums, transported rows and bump remainder use the
corrected face. Every failed face has all corners in this group.
Thus $T_2\ge mt^2/4$. The real part of the coefficient of this
residual is at least $y/2$. Half the price pays $c S^2m$ and
the other half $c y T_2$. This also controls (7) since
$t^{2-p}r_f^p\le r_f^2$ on these faces. Keep the collar cost,
held $5b$ regions, changed references and exponential counts of
A/startup 182–342. They cost $\exp(C_{L,h_*}(1+b)^C m)$, absorbed
with strict slack. No ratio by the collar value is used at a
zero of the bump. At this same-level step the column is identity
and the internal and open sums use the bare sign extension.
The Taylor attachments at hit $C_L(1+b)^C y t^3$ fit
[the mask estimate](masks.md). This initializes the exceptional
**value** estimate. It does not require varying the extra weight
along startup derivative directions.

Every subsequent exclusion or mask correction joins original
supports with their actual assignments and negative predicates.
No new assignment is introduced. $Q_p$ is additive on disjoint
assigned sets even if numerical supports of corrections overlap.
Consequently the same $a$ propagates through all the operations
of [masks](masks.md). It does not decrease with the number of levels.

Impose the original small unmarked and rescaled marked input
bounds in [integration](integration.md), with the value weight
on $K$. For the unmarked branch the weighted output hit for $K$
is at most $C_L e^{-c'_L S^2}$, fitting the next input allowance
after delay. For marks the estimate holds at the rescaling there,
giving bounds by number of incoming occurrences upon restoration.
Iteration requires the corresponding regular hypotheses at each
step and their cover reserves. This is induction on the
**exceptional part** of the generated arrays. No interpolation
between arbitrary unweighted $K$ arrays is licensed by (10).

## 3. Hard groups

At fixed $L$ let $\rho=t_{\rm rep}>0$ and delay until $t,t'<\rho$.
We have $T_P\ge\rho k_{\rm out}/4$ for the $k_{\rm out}$ output hard
sites in $P$ and $R_P\ge\rho k_{\rm in}/4$ for the corresponding fine
hard sites of the retained list. For the latter use only faces
with all sites in the same selected assignment, retaining negative
tests as in Winding/repair. Each assigned vertex must touch some
selected fine seed by N p. 135. The face itself thus lies within
the compulsory $300b$ tests of that product, where its own
default vanishes by $2\delta_{\rm fine} t<t<\rho$. It is a
nondefault seed on the surviving branch. The actual decisions on compulsory
stencils agree with this list by §1 and the retained halos.
Thus even the unweighted-input estimate retains
$$
 e^{-c_L\{S^2 M+\sqrt y S\rho(k_{\rm out}+k_{\rm in})\}}          \tag{11}
$$
with counts summed across products. For weighted generated
entries one may also use $c_{L,p} u\tau^{2-p}\rho^p$ per hard
site of that scale from (7),(10). Split fixed fractions if using
both prices. A portion of the output tilt can be spent at evaluation
or transmitted in full for induction. It cannot be spent twice.

For the ordered groups of Odd/charts 136–212 use the fixed $R$
there. Lift representatives of its $k$ sites along a spanning tree.
Their span is at most $4R(k-1)+2R$
including buffers. Failure of the small-group test requires
$k\ge n/(16R)$ on that lattice. Separate groups have disjoint
hard sites. Thus $j$ such groups in a connected result cost
at least $c_L\sqrt y S\rho n_s j$ in (11), including fine groups
since $Ln_s\ge n_s$. The same estimate for the sum restricted
to at least $j$ failures follows by reserving this part before
integration. It uses the ordered lifts and sign-normalized rule
for nonsmall groups, with no entropy for alternate orderings.
