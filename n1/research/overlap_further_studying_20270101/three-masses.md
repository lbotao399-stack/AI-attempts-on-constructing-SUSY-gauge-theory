# Two successive comparisons with three physical mass insertions

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. This is the separated-field argument
for [Chiral contraction (2)](chiral-contraction.md). It uses
the original AP field hypotheses of
[Filtered multiplication §§1–3](filtered.md),
[Unequal distances](unequal-scales.md),
[Displaced pairs](displaced-pairs.md) for **the pair $SS$ only**,
and the reflection and energy estimates in those notes.
No hypothesis about $X^2$ is used. For the two descendants
of $S$ use [Translation square §§1–2](translation-square.md).
Keep the low graded spaces of
[Physical §§1–4](../overlap_quantum_supercharge_rigidity_20261229/physical.md).
Nothing about the graded ranks of a general input is needed.

We compare the two actions of $S$ on a homotopy for
$L^2-\xi$. The fourth position is an arbitrary field $v$,
possibly odd and **not necessarily closed**. It never moves.
All variations below are Hom differentials on maps out of
$v$. Thus a variation on this last field cancels against
the input term, even on a column containing a divergent
lower coefficient. When forgetting the compact symmetries
we keep the dimension bound and parity. Calculations use
a fixed finite system of input subcomplexes, enlarged to
include the needed images of $L$ and $q$. For a map of
dimension shift $a$, a component from dimension $w$ to
$w+a+j$ has excess $j$. The variation has shift $a+1/2$
and does not increase excess. All excesses within one
calculation are integers.

## 1. Two different primitives for a displaced pair

Use unit orthogonal directions $e,f$. Fix $h=s e$.
For a pair of masses put its primitive at the right point
$z$ and write $P_s(z)$ for the zero form of Displaced
pairs (2) at extra order $K$. We use both equations there:
\[
 \begin{split}
 S(z-h)S(z)&=qP_s(z)+\xi+E_s,\\
 a(z-h) S(z)+S(z-h)a(z)&=d_z P_s(z)-q L_s(z)+E'_s .
 \end{split}                                                        \tag{1}
\]
Here $a$ is the one-form descendant of $S$ with $q a=dS$,
and the errors have the fixed-test and reflected estimates
of that note. Also $d a$ is a $q$ variation by its (5).
The shift for $P_s$ is $11/2$, that for $L_s$ is six.
This simultaneous translation identity is the reason for
using the descended pair in the first two slots.

For a pair ending with the arbitrary input at $d$ let
$M_u(v)=S(d-u)v(d)$, at first as a separated word.
We use a local odd map $B_h$ at $d$ of shift $5/2$ with
\[
               M_h=L+\partial B_h+E_h .                            \tag{2}
\]
Here $\partial$ is the Hom differential, distinct from
the differential of position. Use the annular sum (4)
of Filtered multiplication through excess $K$ on $S,v$,
then move $S$ from the averaged direction to $-e$ by
integrating $a$. This gives (2) on arbitrary inputs.
The size of the component of excess $i$ of either
primitive is $C s^{i-\epsilon}$. The local error through
the varied order is $O(s^{K+1-\epsilon})$. The same
comparison with the direct expansion as in Displaced
pairs §2 gives its reflected version (3) there, now
with $w+3$ as input dimension in (2). In that comparison
include the variation of $v$ on both sides of the Hom
equation. Only a finite set of input dimensions is used.

The second primitive need not be translated with the pair.
For a larger vector $u$ with $u\cdot e\gtrsim |u|$ use
the following expression, still centered at $d$:
\[
       B_u^*(v)=B_h(v)+\int_{d-h}^{d-u}a(x)v(d).                    \tag{3}
\]
Every segment without further qualification is straight.
As a separated expression
$\partial B_u^*=M_u-L-E_h$ by its endpoints.
The term $B_h$ in (3) is always the **same** local map.
No change of its primitive by a closed field will be
made in the middle of a calculation.

## 2. A family of homotopies

Put $z=d-u$. Use the same $h$ in
\[
 \begin{split}
 T_u(v)={}& P_s(z+h)v(d)-S(z)B_h(v)
            +\int_{z+h}^{d-h} S(z)a(x)v(d),\\
 H_u(v)={}&T_u(v)-B_u^*(Lv).                                       \tag{4}
 \end{split}
\]
In the first product, the primitive of the pair is
at $z+h$. In the second the primitive of the last
two labels is at $d$. In fact
\[
 \partial T_u=M_u L-\xi\,1+\text{pair errors},\qquad
 \partial H_u=L^2-\xi\,1+\text{pair errors}.                       \tag{5}
\]
The sign in (4) follows by taking the upper minus the
lower endpoint. The triple never requires a descent
of $v$ or $Lv$.

Use the expansions at $d$ through excess zero in (4).
The resulting maps, still denoted by $H_u$, obey the
second identity of (5) with coordinate error $o(1)$.
They need not be bounded before passage to the linear
equations. We give the estimates in §§4–5 below. The
purpose of (3) is that the primitive for a large pair
contains precisely the path needed in the next comparison.

## 3. The polygon acting on $v$

Take $d=u$, hence $z=0$, and let $t\ll |u|$ be an
intermediate length with $s\ll t$. Put
\[
 c=t(e+m f),\quad b=d-u',\quad u'=t(e-m f).
\]
Use first $u=R e,m=1$, and then $u=T(e-f),m=2$.
In the first polygon $t=T$, in the second $t=T'$.
On the positions $x,y$ of the middle masses use the
five successive vertices
\[
          (h,d-h),\ (h,c),\ (c-h,c),\
                     (b,b+h),\ (b,d-h)
\]
and return to the first. The integrand is
\[
      S(0)\big(a(x) S(y)+S(x)a(y)\big)v(d).                        \tag{6}
\]
The integral is a Hom boundary by filling with triangles
as in [Four-point Ward §1](four-point-ward.md). Indeed
the three successive $e$ gaps in the entire convex hull
are at least $s$. The mixed derivative uses $a(x)a(y)$
with that order. The pure terms use $d a$. In the second
polygon one can measure height by the linear coordinate
$x\cdot(e+f)$, which vanishes at both ends $0,d$.
The two middle positions on the third edge then have
height at least $t-O(s)$, since $m=2$. For the first
polygon use $x\cdot f$. The geometry for the other two
short pairs uses the $e$ gaps at least $t-O(s)$.
Consequently the margins used in Four-point Ward §3
hold for both polygons.

Let $G$ be the triple in the first line of (4) on
$S,S,S$, with endpoints $0,c$, using $P_s$ on **both**
end pairs. Expand this triple at zero. Its variation
is $\xi(S(0)-S(c))$ up to the pair errors.
Integrating by parts on the first, third and last
edges, modulo Hom boundaries, gives respectively
\[
 \begin{split}
 &P_s(h)\big(S(c)-S(d-h)\big)v(d)
                 +\xi\int_{d-h}^{c}a(y)v(d),\\
 &S(0)\big(P_s(b+h)-P_s(c)\big)v(d),\\
 &S(0)\big(S(h)-S(b)\big)B_h(v)+
                        \int_b^h S(0)a(x)(Lv)(d).
 \end{split}                                                        \tag{7}
\]
For the last line apply (2) to the last two slots and
use $a\,\partial B=(dS)B-\partial(a B)$.
At the double corner the terms left are
\[
 S(0)S(h)B_h(v)-P_s(h)S(d-h)v(d)
  =\partial(P_s(h)B_h)(v)+\xi B_h(v)-P_s(h)Lv
\]
up to errors. Including the two unaltered edges, (7)
therefore gives, modulo boundaries and errors,
\[
 \begin{split}
 0={}& G\,v(d)+S(0)T_{u'}(v)-P_s(h)Lv
                -\int_h^b S(0)a(x)(Lv)(d)\\
    &\quad+\xi\left(B_h(v)+\int_{d-h}^c a(y)v(d)\right)\\
  ={}& G\,v(d)+S(0)H_{u'}(v)-T_u(Lv)
                  +\xi\left(B_h(v)+\int_{d-h}^c a(y)v(d)\right).
                                                                     \tag{8}
 \end{split}
\]
For the second equality the missing segment is exactly
$\int_{d-h}^b$ in $B_{u'}^*$, in reverse order to the
rest of that line. This is why $H_{u'}$ here can be
used **unchanged** as the outer homotopy of a second
polygon translated to the endpoint of its own input.
All products in these equations are at positive distance
except for the already specified local maps.

## 4. Expansion orders for the two comparisons

Here are details of the estimates. Work on finite adapted
bases and their variations, including any extra inputs
of the fixed map $L$. Call the outer scale of a polygon
$r$ ($R$ or $T$), its intermediate scale $t$ ($T$ or $T'$).
Use
\[
         T=R^{1+\eta},\qquad T'=T^{1+\rho},\qquad
                  s=(T')^{1+\sigma}.
\]
Write $D=w+17/2$ for the order of the relation at input
dimension $w$. The local primitives of the relation are
expanded through $D-1/2$. Test the output at the fixed
endpoint $d$, in a translated chart with that point at
the origin. The same finite family of detecting words
can be used throughout a polygon by the third-direction
construction of Four-point Ward §1. For identities
involving an endpoint expansion one can also compare
the local coordinates on separate fixed testing families
on the requisite side, as in [Two triples §2](two-triples.md).
Include their charge variations. Use translation-covariant
local coordinates for $H_{u'}$ in the two comparisons.
Two determinations through a specified order with
the stated errors give the same coefficients up to
those errors by a fixed separating minor. In particular
we can use the same local expansion on a translated copy.

**Scalars.** For a cluster of nominal dimension $d_*$ at
scale $r$ and relative gap $\delta$, the scalar of the
uncentered expansion also obeys
$C r^{-d_*-\epsilon}\delta^{-B}$ on the fixed lists used
here. One way to see this is to keep the number $N$ in
[Expansion §§3–5](../overlap_adjoint_20261205/overlap_schedule_expansion_dec27.md)
when applying (16) there with empty exterior. For the
normalized cluster multiply each label by the relative
gap power of Unequal distances §2. Lemma 1(c) of
Expansion and its (13) bound the scalars above and
below the merge by $\Xi_q^C$, using the geometric sum
below the merge. The subtracting singleton of Lemma 3
has the same bound by its coefficient estimate and the
one-label bound of §5. Hence $N$ and the value with
empty exterior are $O(\Xi_q^C)$ before undoing the
normalizations. Apply the point telescopes of Unequal
distances §4, which are absolutely summable in these
same label bounds. Undoing the rescaling gives the stated
estimate. This use of the scalar is needed for the
triple ending in an odd $v$. For the local expansions
take the unit coefficient exactly. Fixed powers of
$\Xi_q$ are absorbed in the slack as in Expansion (20).

**Choice of constants.** For a coefficient of excess $j$
at a scale $r$, the usual size bound is $C r^{j-\delta_0}$
with a small loss $\delta_0$. Negative excesses have
fixed lower bounds from nonnegative dimensions. Fix
an integer $B_0$ larger than ten times the sum of the
absolute lower bounds needed in a term, counting also
two successive compositions and the variation of an
input. These bounds depend on the original inputs only:
at a new join use the sum of the **nominal** dimensions
before excess. In particular they do not grow with a
positive extra order in any of the expansions. Choose
the three exponents small enough that
$B_0\log(s/R)/\log R<1/8$. Require the analogous bound
for the original four-point losses at order $D-1/2$
and all zero-extra-order triple and two-point losses
on the original lists. These are a finite number of
requirements. They give vanishing errors for the filling,
since the two descendants cost at most one dimension
and the area gives two powers of $r$.

Choose $\eta$ first. In the first polygon choose a large
fixed extra order $A$ for the expansion of the short
triple across the outer margin. For a triple of nominal
dimension $b_*$ its reflected error beside the outer
field and the fixed tests is bounded by
\[
 C r^{-C_0} t^{-b_*-\epsilon}
         (t/r)^{b_*+A+1}(t/s)^{B_A}.                              \tag{9}
\]
This follows from the reflected unequal-distance estimate
with the length of the integral included. The finite
power $C_0$ is independent of $A$ by Displaced pairs §3.
For an endpoint involving one primitive of excess $i$,
the last factor is replaced by $s^{-\epsilon}(s/t)^i$,
since the actual remaining distance is comparable to $t$.
The integral in (3) at this join is a two-field integral,
with separation at least $s$ and length $O(t)$, so use
(9) with the two-field loss. Any component of $Lv$ below
its upper bound improves the dimension power. Local
terms from $B_h$ are retained directly. Choose $A$ to
leave at least two powers of $r$ before the last factors.
Now choose $\rho$ and an upper bound on $\sigma$ so
small that (9) tends to zero and all the short expansions
through that order have loss $\delta_0<\eta/16$ in the
power of $t$. The first term of (3) at high positive
excess costs $s^{i-\epsilon}$, hence also meets that
bound. Repeat for the second polygon after fixing
$\rho$, increasing its own order $A'$ and then decreasing
$\sigma$ to obtain a loss $<\rho/16$ for the second
short expansions. The common map at scale $T$ only
needs the high order of the first comparison.

Finally choose $K$ for both short pairs. At every
replacement using (1),(2) their reflected errors beside
the indicated outer fields have bound
\[
             C R^{-C_1}(s/T')^{K}
\]
after a fixed enlargement of $C_1$ independent of $K$.
The smallest available plane margin is comparable to
$T'$. At a double corner the opposite primitive on
the far side costs at most
$C r^{-b-\epsilon}s^{-\epsilon}\sum_{i\le K}(s/r)^i$
at its nominal dimension $b$, by the last estimate
of Displaced pairs §3. Thus no exponent proportional
to $K$ has appeared on the wrong side. Take $K$ large
enough also for all the higher-order instances of (5)
and for the fixed two-point orders below. The final
expansion slacks can be decreased to meet all the
reflected distance requirements and all finitely many
strict power inequalities.

With these choices the expansions of (4) at scale
$z_*=|u|$ have coefficients through each required order
$A_*$ bounded by $C z_*^{j-\delta_0}$ and fixed-test
error $O(z_*^{A_*+1-\delta_0})$. Here use the smaller
loss just specified at a short join, and any sufficiently
small fixed loss, say below $1/8$, at the outermost
scale. Indeed the segment uses Unequal distances (1)
with the length included and the endpoints use
$s^{i-\epsilon} z_*^{j-i-\epsilon}$. The Hom identity
(5) holds in local coordinates to that precision by
moving the variation to the fixed tests and back.
Truncating to excess zero loses at most
$O(z_*^{1-\delta_0})$ since the Hom differential
does not increase excess. A higher-order expansion can
be used for this truncation. This proves the first
equation needed in (2) of Chiral contraction up to $o(1)$.

**Primitives on long edges.** Integrating by parts
in (7) removes variations of products on three
positions, with one local primitive of excess $i$
and a path of length $O(r)$. The extra-order
choice $K$ was made after the scale ratios. To
avoid a requirement on $\eta$ or $\rho$ involving
a loss depending on $K$, choose a fresh positive
$\lambda$ smaller than the relative gap exponent
of the intermediate scale. When the least distance
$\tau\ge r^{1+\lambda}$, use the direct three-point
estimate through $D-1/2$, costing
$C s^{i-\epsilon}r^{1-i-\epsilon-\lambda B_K}$
after integration. Take $\lambda B_K<1/8$.
Otherwise the third field is at distance comparable
to $r$ since the diameter is comparable to $r$:
on the moving-pair edge the two outside points are
fixed, and on each of the other edges a fixed end
and the collapsed pair are that far apart.
Expand the close pair first at distance $\tau$
with an arbitrarily high fixed order chosen after
$\lambda,K$. The reflected error gains arbitrary
powers from $\tau/r\le r^\lambda$. For the remaining
error use exactly the bookkeeping in Four-point
Ward (6), now at order $D-1/2$. If the primitive's
excess is assigned as $i_1=i,i_2=0$ for membership
in the close pair, and reversed otherwise, the
bound is
\[
 C r^{1-\epsilon}s^{-\epsilon}\tau^{-\epsilon}
       (s/\tau)^{i_1}(s/r)^{i_2}(\tau/r)^j ,
\]
where $j$ is the excess relative to the nominal
close dimensions. This tends to zero by the lower
bounds in the definition of $B_0$. A separating
plane at the close join can use either orientation
by tilting toward the fixed exterior direction.
At the double corner use the two-field estimate
$C s^{i-\epsilon}r^{1-i-\epsilon}$ for the sum
$i$ of the two excesses. These bounds also hold
on the fixed varied tests. Therefore the variations
discarded in (7),(8) are actual local Hom boundaries
through $D$ up to vanishing errors.

## 5. The two outer products

We now take top coordinates of (8) at $d$, modulo
top Hom boundaries. The same choice of $s$ is used
in every term.

First the last line proportional to $\xi$ is six
dimensions below the required order. For the local
$B_h$ only excess six could contribute, and costs
$O(s^{6-\epsilon})$. For the path from $d-h$ to $c$
the top estimate is $C r^{6-\epsilon}(r/s)^B$
and the error is one power better. The term
$B_u^* L^2$ below will be retained, whereas
$\xi B_u^*$ has the same six-power saving.

At either short triple write $b$ for its assigned
dimension, $j$ for its excess. After (9) the outer
expansion with the remaining field to order $D$
costs
\[
        C t^{j-\delta_0}r^{1-j-\epsilon}
\]
in error. The top reading for $j>0$ is bounded by
$C t^{j-\delta_0} r^{-j-\epsilon}$ and vanishes
since the short loss is less than one sixteenth
of the corresponding scale gap exponent. Thus
keep just $j\le0$. This argument also treats a
local summand of (3) with $j>A$ by the same
two-point estimate directly, without a reflected
truncation error. Any unit is kept as a scalar
with its marked location.

For $G$ the retained part through $17/2$ has
\[
                   qG_{\le}=O(t^{1-\delta_0})
\]
in **unscaled** coordinates by its variation above
and the Taylor expansion of $S(c)-S(0)$. There are
no odd classes of $q_{\rm gr}$ through dimension
$17/2$, in any symmetry. Indeed $|n|\le w$ by
the jet spins in [Symmetry](../overlap_adjoint_20261205/overlap_schedule_symmetry_dec26.md),
so $N\le 34/3$ here. The supplied graded table
has no such odd class. Use a triangular contraction
as in Chiral contraction §2. On these odd fields
$1=q s_0+s_0 q$, where $s_0$ lowers the dimension
bound by $1/2$; the projected odd part is empty.
Thus $G_{\le}=q(s_0 G_{\le})+O(t^{1-\delta_0})$.
The component of $s_0 G_{\le}$ at dimension $8+j$
costs at most $C t^{j-\delta_0}$ since a component
of higher excess can contribute to a lower one
only. Multiply by $v(d)$ and expand at $d$ through
$D-1/2$ before varying. The preceding error bound
applies, and the small term after contraction gives
$o(1)$ at top since its possible dimensions are
at most $17/2$. Consequently $Gv(d)$ is zero
modulo top Hom boundaries to this accuracy. This
step uses no assumption on the odd classes of the
input or output of $H_u$.

It remains to evaluate $S(0)H_{u'}(v)$, where the
retained $H_{u'}$ is a **local** map at $d$. Let
$J$ exceed twice the sum of the absolute lower
bounds for its negative excesses and for those
of the finitely many outer two-field maps on
these components. Increase $K$ in §4 if necessary.
Use (3) through excess $J$ on these outer inputs,
now as a local map at $d$. In coordinates
\[
 M_u^{\le J}=L+\partial (B_u^*)^{\le J}
                                      +O(r^{J+1-\delta_1}).
\]
Indeed (2) with (3) proves this on fixed tests.
Truncate $B_h$ above $J$ for this comparison at
cost $O(s^{J+1-\epsilon})$, and expand the integral
at $r$ with relative gap at least a constant times
$s/r$. The extra order $J$ depends only on the
initial lists, so include its two-point losses
in the first smallness choices of §4. One can
take $\delta_1<1/8$. Components at excess $i$
of the primitive are bounded by
$C r^{i-\delta_1}+C s^{i-\epsilon}$.
The same bound works on all inputs of $L^2$
and the variations needed in the composition.

Compose before truncating to total excess zero.
The displayed error times the largest negative
power from $H_{u'}$ is $o(1)$ by the choice of $J$.
For $B_u^* H_{u'}$ the components of total excess
$i+j>0$ have $i>0$ and bound
$C r^{i-\delta_1} t^{j-\delta_0}$ up to a fixed
factor. They tend to zero even at the lowest $j$
by §4. Their variations also tend to zero. Thus
one may discard the top Hom boundary coming from
the nonpositive part of that composite. In the
remaining product $B_u^*\,\partial H_{u'}$ use
(5) after the inner expansion. Its error through
excess zero is $O(t^{1-\delta_0})$. To reach
the top it multiplies only **nonnegative** excesses
of $B_u^*$, since both maps are now composed without
another variation. The resulting error vanishes.
Consequently at the top, modulo boundaries and $o(1)$,
\[
 \begin{aligned}
 S(0) H_{u'}(v)
   &\equiv L H_{u'}(v)+B_u^*(L^2-\xi)(v),\\
 T_u(Lv)&=H_u(Lv)+B_u^* L^2(v).
 \end{aligned}
\]
The plus sign follows from
$\partial(BH)=(\partial B)H-B\,\partial H$.
For the second expansion the use of a larger
dimension bound on $Lv$ is harmless: if an
actual component is lower, the missing positive
excess needed at the top decays by its scale
estimate. The two $B_u^* L^2$ terms cancel
in (8). We have proved precisely the top
relation
\[
       L H_{u'}-H_u L=o(1)
                   \pmod{\operatorname{im}\partial_{\rm gr}}.      \tag{10}
\]
No assumption of vanishing lower symbols for the
general input and no translation of that input
was used.

## 6. Exact linear equations

Use the three maps of (4) at displacements
$R e,T(e-f),T'(e-2f)$ on the same finite lists.
By (5) their three full variation errors go to
zero. By (10) both successive top commutation
errors go to zero in the quotient by boundaries.
Before taking limits project onto the compact
symmetries of the maps, including the prescribed
weight and charge shifts. This is allowed since
$L$ is equivariant, the variation intertwines the
corresponding projections and both right sides
are equivariant. The centers and displacements
in deriving (10) did not have to be invariant.
These five equations form one finite affine
linear system after fixing the cuts. A linear
image in finite dimension is closed. An exact
solution therefore exists, with no upper bound
on the norms of the approximate solutions needed.
Applying the finite-row argument in Chiral
contraction gives the requested compatible maps
with the top interpretation of the second line
of (2). All statements refer to the physical
hypotheses specified above. They do not verify
the underlying AP expansion or evaluate the
separated square.
