# Both orientations of the last run and absolute spectral control

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C14, D01, D02, D04 and D10.
Li Botao, operator. OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
Use [the physical mass and rays](overlap_radial_target_dec23.md)
at **1bdc2e8810acd441e88775680791155dcc110400**.
All constants below can depend on the fixed compact set.
Assume first unit $C^1$ balls and any anchor in the box.

## 1. Localization of the two time orders

Write $\ell=1+\log\beta$, $L=\lceil\beta\ell^2\rceil$,
$h=\lfloor\beta^{1/25}\rfloor$, $t=\beta^{-1/10}$ and
$\Pi_t=\mathbf1_{[0,t]}(|D|)$. The event in [box rows (1)](overlap_thermal_boxes_rows_dec23.md)
can be extended to include all the columns of the target, so
$$
     \boxed{\displaystyle
       \sup_v\|\Pi_t v\|_2\le C\beta^{-3/50},\qquad
       \mathbb P_m(\text{failure})\le C a\beta^5 .}                  \tag{1}
$$
Here use a fixed large enough $c_0$ in box rows §1 and
$i\ge j+c_0$, so one tile of side $n=16\cdot3^{j+c_0}$ contains
all the relevant links with the margins there. Include $C^{-1}v$
and conjugation of either input. The projection is on the full
torus. The mass in its probability is in the whole target window.

Here are the changes in the [conditional reveal §§1–3](overlap_thermal_rows_transverse_dec23.md),
blob **53fea317e17f13c2a67a9b011fba90155c7e215f**.
With $K_h$ the average of the $h^3$ spatial shifts defined
there, two different offsets in $\|K_h v\|_2^2$ use distinct
spatial lines at a common time. There is **one anchor** in
this squared norm. Its time coordinate $Y_t$ determines both
directions of approach. Discard the layer
$|X_t-Y_t|\le 4aM(L+2)$. Its fine count is at most
$C n^3 M(L+2)=o(n^4\beta^{-1/6})$. Otherwise the last step
contains at least $L$ time bonds on the final spatial line.
When $X_t>Y_t$ every other time bond in either path is earlier
than the last interval, in the increasing order of times.
When $X_t<Y_t$ every other time bond is earlier in the
**decreasing** order. In the second case its matrix on each
bond is inverted, so the conditional mean matrix is the
adjoint of the forward one with the same norm.

Under the open pure probability condition on all but one
parity of internal temporal lines as in box rows §1. The
good-bond criterion is measurable with that conditioning,
and the free bonds have independent laws. Apply the
exponential estimate separately to the two sums, ordering
the disjoint windows within each residue in its own time
order. A line in the new window is used in at most two
terms at that time for a fixed offset pair. The starts
of both paths may depend on already revealed links. The
two probability bounds can be added without independence
between the sums. Thus the failure bound at threshold
$C n^4\beta^{-1/6}/L$ is at most
$8e^{-c n^4\beta^{-1/3}/L}$ for each residue and offset
pair. Windows with fewer than half good bonds use just
the count of incident large deficits on the tile, exactly
as in box rows. Equal offsets cost $C(an)^4 h^{-3}$.

For fixed anchors this argument uses only a finite union.
To see the stated supremum, in any one coordinate the
rounded division points on the segments change when
$(1-j'/M)Y_\nu+(j'/M)X_\nu$ crosses a rounding threshold,
$0\le j'<M$. Here $j'$ labels a step and $\nu$ a fixed
coordinate. There are at most $C M n^2$ threshold values
as $X_\nu$ and the rounded site vary. Add the layer
endpoints and include singleton threshold values if
needed for ties. The four coordinates thus give only
polynomially many cases. The test net on one physical
box has log size at most $C\ell(1+(an)^4\beta^{2/3})$,
using the same rounding mesh as in transverse §3.
Extend the tests by zero from their common compact
support within the box. The new logarithmic costs are
$o(n^4 s)$ with $s=\ell^{33}\beta^{-3/2}$. For the mass
in the action, change to the open sea probability by
the second moment in [pressure (5)](overlap_thermal_boxes_pressure_dec23.md)
and to the torus marginal by pressure (4). The exponent
$n^4\beta^{-1/3}/L$ dominates $n^4s$, so the same binary
entropy argument gives $C a\beta^5$ as in box rows (2).

The deterministic projection argument of [projection §§1–2](overlap_thermal_rows_projection_dec23.md),
blob **f9e3b8cf1139df9e3271854de6166fed85549e6b**,
now uses only the column modulus, the same tile face sum,
the compact margin and $\|K_h v\|_2$. It gives
$$
 C\left(\ell^{1/2}\beta^{-1/10}+h t+h^{-3/2}
                                       +\beta^{-1/12}\right)
                         \le C'\beta^{-3/50}.
$$
This also covers the paths obtained by reflecting every
point before rounding back to a common time convention,
or by reflecting all the rounded vertices and runs together.
In the latter case reflect the fixed tie choices and reverse
the time order in the reveal. The resulting finite union
does not alter (1).

## 2. Total variation in singular value

Use any disjoint Borel partition $\mathcal P$ of $[0,1]$,
at first finite, and write $P_I=\mathbf1_I(|D|)$. For
two ordinary tags define the field-dependent entries
$$
 B_{ij'}(I)=a\,v_i^T P_I D_m^{-1} C^{-1}v_{j'} .
$$
These are skew matrices on the tags. In fact
$D^T C=C D$ and unitarity of $C$ give
$\overline D=C D^\dagger C^{-1}$, hence
$(D^\dagger D)^T=C D^\dagger D C^{-1}$ by normality.
The projectors transpose by the same rule and commute
with $D_m^{-1}$. At every field on the event in (1),
$$
 \boxed{\displaystyle
 \sum_{\substack{I\in\mathcal P\\{\rm bands}}} |B_{ij'}(I)|
          \le C\big[(a/m)\beta^{-3/25}+a/t\big]
          \le C'\beta^{-1/50}.}                                     \tag{2}
$$
Refine at $t$, use Cauchy–Schwarz on the separate projected
norms of $\overline v_i,C^{-1} v_{j'}$ and the inverse
norms $1/m$ below and $1/t$ above $t$. The first term
includes the exact kernel. On the entire support the same
sum is at most $C a/m$ by orthogonality. The argument
simultaneously bounds the supremum over all partitions:
one may simply use each separate singular value at the
given field and then sum. In particular the estimate also
allows arbitrary sharper cuts inside a shrinking window.
No absolute moment of a zero-mass inverse is used.

Use a commuting marker $z_I$ per band on the ordinary part
of the skew exponent, leaving the mixed part fixed. Let
$H(z)$ denote the resulting conditional source polynomial,
$H_{\rm mix}$ the mixed exponential alone. In the weighted
exterior norm of the target sum the absolute values also
over all marker coefficients with unit weight. For total
tag radius at most $R$, uniformly in every fixed finite
list, one obtains
$$
 \boxed{\displaystyle
       \mathbb E_m\sup\|H(z)-H_{\rm mix}\|_{r,z}
                                     \le C_R\beta^{-1/50}.}          \tag{3}
$$
Indeed the mixed exponent has norm $C R^2$ by the compact
support, the ordinary one at most $C R^2\beta^{-1/50}$
by (2) on the good event. Use the exponential series
in the submultiplicative norm. Off that event the price
is bounded by $C a\beta^5 e^{C_R(1+\beta^{1/10})}$ in expectation.
This is smaller than every inverse power of $\beta$. As in
the earlier series proof the supremum can be taken over
countably dense finite arrays separately for each length.
For arbitrary partitions use the finer measurable sum over
the finitely many distinct ordered singular values. The
result permits bounded full-link spectators after taking
the absolute sum and countable summable tag lists by
exhaustion. With no markers the full original polynomial
is recovered. The kernel term at positive mass has not
been used to replace the separate vacuum denominator at
$m=0$.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
