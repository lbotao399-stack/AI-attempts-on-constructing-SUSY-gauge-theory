# A physical relation between the two odd products at weight four

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. Assume the physical hypotheses of
[Second arrow](second-arrow.md) and the continuum estimates of
[Displaced pairs](displaced-pairs.md) on the same AP trajectory.
In the notation of [Four products](four-products.md) and Second
arrow we obtain
\[
                 \boxed{\quad g J d=u v \Delta d_U .\quad}          \tag{1}
\]
Here $g,v$ read $SU,YX$ on the graded line $V$, respectively.
All units can be chosen independently subject to using the same
basis each time a line occurs. If $p\ne0$, multiply
$g a_Z=u a_C$ by $J$, then use $v a_Z=p a_X$,
$a_X=-\xi d/\Delta$ and $J a_C=-p\xi d_U$. This proves (1)
in that case. The point is to prove it **also at $p=0$**, where
those equations alone lose information.

Assume henceforth $p=0$. Then $u,g\ne0$. In particular (1)
will give $v=0$ if and only if $J=0$. In the other case the
two arrows both vanish by Second arrow. The common zero is still
undecided by this relation. The proof uses a separated four-point
identity on two real directions. It does not assume an extension
of filtered associativity to four inputs.

## 1. Five paths

Fix orthogonal unit vectors $e,f$ in real four-space and put
\[
  d_0=R e,\qquad T=R^{1+\eta},\qquad s=T^{1+\rho},\qquad
  c_0=T(e+f),\quad b_1=d_0+T(-e+f),\quad h=se .
\]
The four ordered fields are $A=S(0), B=S(x), E=X(y), F'=X(d_0)$.
The prime distinguishes the last label from $C_6$. Move $(x,y)$
along the polygon with successive vertices
\[
 (h,d_0-h),\quad (h,c_0),\quad (c_0-h,c_0),\quad
 (b_1,b_1+h),\quad(b_1,d_0-h)
\]
and return to the first. All convex combinations have the three
successive $e$ gaps at least $s$. Integrate
\[
                A\big(a_B(dx)E+B a_E(dy)\big) F' .                \tag{2}
\]
This integral is a separated $q$-boundary. Fill by triangles.
The pure components of the exterior derivative are given by
Displaced pairs (5). Its mixed value on $v$ in the first and $w$
in the second variable is
\[
         A\big(\partial_v B\, a_E(w)-a_B(v)\partial_w E\big)F'
                    = q\big(A a_B(v)a_E(w)F'\big).
\]
The filling has area $O(R^2)$, the descendant increment is at
most one and the input sum is twenty. Its primitive can be
expanded through nineteen with vanishing error on varied tests
by Unequal distances (1), choosing $\eta,\rho$ small. Thus (2)
integrated around the polygon is zero up to $o(1)$ after applying
a fixed top detector at $39/2$ for $V$ annihilating lower fields
and $q$ of all fields through nineteen.

Use the **same** detecting functionals on every edge. Choose a
third orthogonal direction $g_0$ and take all test points in a
small ball about $g_0$ strictly away from the cluster. Such tests
separate each finite cut by real analyticity off the diagonals
(Operators, Lemma 2) and the null quotient. Indeed the ordered
configuration of distinct exterior points avoiding the center
is connected. For every separating plane used in the $e,f$ plane,
tilt the normal pointing to the exterior side by adding $g_0$.
This puts all testers on that side while preserving the planar
margins up to a fixed factor. This works for either orientation.
Variations of tests have the same points.

## 2. Endpoint cancellation

On the first edge replace $AB$ by $qP_{AB}+\xi$ and integrate
by parts, keeping $P_{AB}$ at $h$. On the third edge translate
the short pair together using Displaced pairs (4), keeping
$P_{BE}$ at $y$. On the last edge replace $EF'$ by $qP_{EF'}$,
keeping the latter primitive at $d_0$. Modulo variations the
three endpoint expressions are
\[
 \begin{split}
  &P_{AB}\big(E(c_0)-E(d_0-h)\big)F',\\
  &A\big(P_{BE}(b_1+h)-P_{BE}(c_0)\big)F',\\
  &A\big(B(h)-B(b_1)\big)P_{EF'} .
 \end{split}                                                       \tag{3}
\]
The sign of the last edge follows from
$a_B qP=(\partial B)P-q(a_B P)$. At the double corner the sum
$AB P_{EF'}-P_{AB}EF'$ equals
$q(P_{AB}P_{EF'})+\xi P_{EF'}$ up to the pair errors.
The extra terms with $\xi$ are this single primitive and the
first-edge integral $\xi\int a_E F'$. Both have six units less
dimension than the required bound and vanish on the detector
in the limit. The estimates for these manipulations are below.

Adding the unchanged second and fourth edges leaves exactly
\[
             G_{SSX}\, F' + A\,G_{SXX}                              \tag{4}
\]
with the zero forms of [Two triples (1)](two-triples.md).
The first has endpoints $0,c_0$, the second $b_1,d_0$. No
arbitrary choice of a primitive of $SX$ is made at either end
of the third edge.

## 3. Three scales and the integrated errors

Here are details of the order choices. Write $\alpha$ for
$(1+\eta)(1+\rho)-1$, so $s=R^{1+\alpha}$. Use the following
convention throughout. A term with actual dimension sum $D+i$
and coefficient $O(s^{i-\epsilon})$ has excess $i$ relative
to $D$. In this proof $i$ is bounded below by a fixed negative
number independent of all additional expansion orders. We can
take $-100$ for the sum of any negative lower bounds occurring
in one estimate. Require $100\alpha<1/8$. On the original
four-point lists, and the first-edge integral with $\xi$,
also require $\alpha B<1/8$ for the fixed unequal-distance
losses through the orders in §§1–2. These requirements fix a
small upper bound for $\eta,\rho$.

* First fix $\eta>0$. Choose $L$ large for the expansion of
  either short triple with its one outer field at distance $R$.
  The reflected error after integration on the short segment
  costs at most
  \[
          C R^{-A} T^{-w-\epsilon}
              (T/R)^{w+L+1}(T/s)^{B_L} .                           \tag{5}
  \]
  Here $A$ is independent of $L$ by Displaced pairs §3,
  and the length contributes the power $T$ already included.
  The same estimate holds for either endpoint primitive at
  excess $i$ with the last factor replaced by
  $s^{-\epsilon}(s/T)^i$. Indeed those two fields are separated
  by a distance comparable to $T$ and one uses the ordinary
  reflected two-point estimate. Constants can depend on $K$.
  Choose $L$ so the part before the last factor has two powers
  to spare. Now choose $\rho>0$ and slacks small enough for
  these bounds and Two triples with, say, $\delta<\eta/8$.
  This gives $o(1)$ errors also on the actual outer readings.
  The expansions in (5) use the sections of Unequal distances
  and Expansion with the reflected estimate. A change of local
  coordinates within their error costs the same powers by (30).
* Next choose $K$ large. On the first and fifth edges the
  fixed short pair is separated from the two other points by
  an axial plane with margins at least a constant times $T$.
  On the third edge the moving pair is at height $T$ in the
  $f$ direction and a plane at height $T/2$ works throughout.
  At the double corner use a margin comparable to $R$.
  Thus all errors from (4) of Displaced pairs cost at most
  $C R^{-A'}(s/T)^K$ with $A'$ independent of $K$. This
  includes an opposite primitive at the corner by its §3.
  Increase $K$ for Two triples as well. Choose the estimate
  slacks small enough for every reflected distance condition,
  using $s\ll T\ll R$ with fixed positive power gaps.
* At the corner expand $P_{AB}P_{EF'}$ through nineteen.
  For total excess $i$ the error costs
  $C s^{i-2\epsilon}R^{1-i-\epsilon}=o(1)$. The field
  $\xi P_{EF'}$ at $d_0$ gives a top reading tending to
  zero by Taylor expansion: for $i\le6$ the bound is
  $C s^{i-\epsilon}R^{6-i}$, and for larger $i$ use the
  bounded separated tests directly. The other term with
  $\xi$ has a two-field expansion at $R$ through $39/2$
  with integrated top coefficient at most
  $C R^{6-\epsilon}(R/s)^B$ and error one power better.

It remains to justify that the **variations** discarded on the
three long edges really have local primitives through nineteen.
Their integrands, before variation, have nominal dimension sum
twenty. They consist of three local fields, with one $P$ or $L_{BE}$
of excess $i$, and are integrated over length $O(R)$.
The minimum distance $\tau$ between these three is at least
a constant times $s$, the diameter comparable to $R$.
Using a polynomial loss for all these lists down to $\tau=s$
could demand a smaller $\eta$ after $K$ was fixed.

Choose instead a new $0<\lambda<\eta$ after fixing $K$, so
small that $\lambda B_K<1/8$ for the finite list of three-field
estimates through nineteen. Where $\tau\ge R^{1+\lambda}$,
expand directly. The integrated error costs
\[
                  C s^{i-\epsilon} R^{1-i-\epsilon-\lambda B_K}.
\]
Where $\tau<R^{1+\lambda}$, the other distances are comparable
to $R$. Expand the close two first, at $\tau$, across a plane
with margin comparable to $R$. Use a sufficiently high fixed
order after $\lambda,K$ are known. The reflected error is
arbitrarily small in powers of $R$ since $\tau/R\le R^\lambda$,
all other inverse powers have fixed exponents and the remaining
field is from a fixed list. Decrease the expansion slack if
necessary. For the subsequent expansion at $R$ write $i_1=i$
if the close two include the primitive and zero otherwise,
$i_2=i-i_1$. Write $j$ for the excess of the close output
relative to the sum of the **nominal** close dimensions.
The total integrated error now costs
\[
 C R^{1-\epsilon}s^{-\epsilon}\tau^{-\epsilon}
       (s/\tau)^{i_1}(s/R)^{i_2}(\tau/R)^j .                        \tag{6}
\]
Indeed the close coefficient is bounded by
$C\tau^{j-i_1-\epsilon}$ and the last expansion has excess
$j+i_2$. The lower bound on $j$ is independent of the high
order, and all three ratios are bounded above by constants
and below by a constant times $R^\alpha$. Thus (6) tends to
zero. Unit outputs obey the same bounds by (30) for a close
pair and ordinary Taylor expansion. A unit used as a local
input can just be retained with its marked location. In a
reflected Taylor estimate use (30) for the next derivatives
on the segment. These estimates hold on the varied detecting
words. The variation of the integrated local field through
nineteen is therefore sufficient. This completes the error
justification of (4).

## 4. Divergent lower coefficients and the change of center

We justify the last multiplication in (4). Expand the short
triple as in (5). Denote the outer closed field by $B_*$,
of dimension $b_*=7$ or $3$. Thus $w+b_*=39/2=:D_*$.
For a local vector at assigned dimension $a$ use coordinates
\[
                   (\mathcal B_R^a v)_j=R^{-j}v_{a+j}.
\]
In fixed adapted bases the charge between these coordinates
at $a$ and $a+1/2$ is $q_{\rm gr}+O(R)$, because a strict
dimension drop beyond the assigned shift costs at least one
power. The analogous statement holds for a derivative between
$a$ and $a+1$. All statements use finite cuts.

The outer expansion of $G_{w+j}B_*$ through $D_*$ has error
$O(T^{j-\delta}R^{1-j-\epsilon})$ on distant tests and their
variations. These errors tend to zero even at the fixed lower
end. For $j>0$ the entire expansion in scaled coordinates at
$D_*$ tends to zero, by
$O(T^{j-\delta}R^{-j-\epsilon})$. Thus discard just those
terms. For $\widetilde G=\mathcal B_R^w G_{\le w}$, (3) of
Two triples implies
\[
       \|\widetilde G\|\le C R^{-1/4},\qquad
       \|q_{\rm gr}\widetilde G\|=O(R^{1/2}).                        \tag{7}
\]
In fact the coordinate remainder is $O(T^{1-\delta})$, the
fixed $X$ term costs $R^6$ and the replacement of the charge
costs $O(R^{3/4})$.

Let $M_R$ be the outer expansion centered at the triple
center, with input and output coordinates scaled as above.
The distance is $R$. On the subspace of inputs through $w$
this map and the version on varied inputs through $w+1/2$
have norm $O(R^{-\epsilon})$. The same holds for the
homotopy moving $B_*$ on this sphere, expanding its path
integral through $D_*-1/2$. This follows termwise from
Expansion (2) and the length bound. For scalars of a pair
use (30). The scaled maps satisfy
\[
     q_{\rm gr}M_R-M_R q_{\rm gr}=O(R^{1-2\epsilon})
\]
with the tensor sign if needed. Indeed the fixed-test Ward
comparison costs $O(R^{1-\epsilon})$ for a scaled basis
column of any excess $j\le0$, since its coefficient $R^j$
cancels the factor $R^{-j}$ in the error. Scaling outputs
through the assigned order cannot increase this discrepancy.
The substitution of the graded charge then costs
$O(R^{1-\epsilon})$. The same argument with the integrated
first descendant gives the difference of the two endpoint
maps as a graded Hom boundary up to $O(R^{1-2\epsilon})$.
Here $B_*$ is fixed and actually closed, so the input variation
in these formulas is just that of the triple slot.

In particular the scaled output has norm $O(R^{-1/4-\epsilon})$
and is graded closed up to $O(R^{1/2-2\epsilon})$ by (7).
This also resolves the **change of center** for the second
triple from $d_0$ to zero. Taylor expand each lower output
through $D_*$. The remainder is at most $O(R^{3/4-\epsilon})$
on fixed tests. The contributions of order $k>0$ to the top
are constant linear combinations of $k$ graded translations
of the scaled component at $D_*-k$, up to $o(1)$. Replace it
by a graded cycle by a fixed splitting. An antiholomorphic
translation kills the class by the opposite supercharge.
For pure holomorphic translations a contribution to $V$
would require an input with $n=9/2-k/2$, $N=16-k$ and
$r=7$. No such class occurs by Physical §3. Thus all these
terms vanish on the detector up to $o(1)$, even when the
unscaled lower components diverge.

We can now take the spherical average of the outer map
centered at the triple. The path homotopy and (7) justify
this on the top detector. The averaged map respects the
compact symmetries. To reach $V$ it therefore uses just
the scalar component of the triple with charge $3$ and
weight $5/2$ or $9/2$, respectively. In those symmetries
**all** strictly lower graded cycles of the triple are
boundaries, by Physical §3. By (7) split off the small
noncycle part and these boundaries, also the boundary
part of the top. Their images vanish on the top detector
up to $o(1)$ by the scaled chain identity and the bounded
fixed splittings. This leaves precisely the two top
coefficients in Two triples (2). On these fixed classes
the sphere gives the physical graded product by Filtered
multiplication (3). Moving the even outer field past the
odd triple introduces no sign.

It follows that the limiting reading of (4) is
\[
                \frac{\Delta}{d}\,v-\frac{J}{u d_U}\,g .
\]
Its vanishing proves (1). In particular no estimate on a
product with a freely chosen, possibly divergent, odd
primitive at a coincident point has been assumed.

[Checks](test_np_four_point.py) cover the geometry, the
boundary signs, the lower classes in the change of center,
power choices and the units in (1).
