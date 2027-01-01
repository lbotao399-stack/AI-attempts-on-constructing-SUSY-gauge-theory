# Pair primitives at positive distance for the physical charge

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. Use the hypotheses of
[Second arrow](second-arrow.md) and the common AP continuum
expansions of [Filtered multiplication](filtered.md) and
[Unequal distances](unequal-scales.md). Include the point energy
bounds of [Operators §5](../overlap_adjoint_20261205/overlap_schedule_operators_dec26.md)
on the same selection. We work in the alternative $p=0$.
Then $u\ne0$ by [First arrow](first-arrow.md). Put $m=-r/u$.

For $A,B$ respectively $S,S$ or $S,X$ or $X,X$ let
\[
 {\cal R}_{SS}=\xi\,1+t kX,\qquad {\cal R}_{SX}=t l C,\qquad
 {\cal R}_{XX}=t m F.                                               \tag{1}
\]
Here $t=\theta_1\theta_2$. We retain the full charge $q$, the
total differential $D$ and the closed lifts $\widehat A,\widehat B$
of [Translation square](translation-square.md). Each pair has
a local odd primitive at contact with these residues, for $XX$
by dividing (3) of Second arrow by $-u$.

## 1. Statement at a fixed direction

Use a unit real vector $e$. Expand about the **right** point $z$.
Let $d=w_A+w_B$, $s>0$ small, $K$ an arbitrary fixed nonnegative
integer. There exists a local odd polynomial in the generators,
$\widehat P_{AB}(s)$ of total dimension at most $d-1/2+K$, with
\[
 \widehat A(z-se)\widehat B(z)=
              D\widehat P_{AB}(s)(z)+{\cal R}_{AB}(z)+E(s,z).
                                                                       \tag{2}
\]
For any sufficiently small $\epsilon>0$, each coefficient of form
degree $j$ and original dimension $d-1/2+j/2+i$ in the primitive
is $O(s^{i-\epsilon})$. The error of degree $j$ is
$O(s^{K+1-\epsilon})$ on fixed distant tests. Its reflected norm,
with the center at distance $h\ge s^{1-\epsilon}$ from a plane,
is bounded, for $0<h\le h_0\le1$, by
\[
             C s^{-d-j/2-\epsilon}(s/h)^{d+j/2+K+1} h^{-\epsilon}.
                                                                       \tag{3}
\]
One may decrease the slack in the distance condition along with
that in the expansion. Constants are uniform in the direction for
each fixed cut. A fixed direction need not preserve left weight.
All relevant weight projections are taken after the operations.

For real $v$ write
\[
       I_v=v^i\iota_i+\bar v^i H_i,\qquad
       a_A(v)=(I_v\widehat A)_0,\qquad L_{AB}(v)=(I_v\widehat P_{AB})_0 .
\]
Here $\iota_i$ contracts the generator $\theta_i$, $H_i$ has the
normalization of Filtered multiplication §1, and $0$ indicates
form degree zero. Write $P=(\widehat P)_0$. Then
\[
 \begin{split}
 A(z-se) B(z)&=qP(z)+({\cal R}_{AB})_0+E_0,\\
 a_A(v)(z-se) B(z)+A(z-se)a_B(v)(z)
             &=\partial_vP(z)-q L_{AB}(v)(z)+(I_v E)_0.             \tag{4}
 \end{split}
\]
The last error satisfies (3) with $j=1$ for bounded $v$.
The dimension of $L$ is at most $d+K$ with the same excess
bound as for $P$, now relative to $d$. These two formulas use
**the same primitive**. They also hold with the left side
translated together any distance for which the error tests or
reflected margin remain admissible.

## 2. Construction

On a single local field $\{D,I_v\}=\partial_v$, by the
superalgebra and the commutation of $H_i$ with translations.
The contraction and $H_i$ are odd derivations on separated
products. In particular
\[
 q a_A(v)=\partial_v A,\qquad
 q(I_v I_w\widehat A)_0=
             \partial_v a_A(w)-\partial_w a_A(v).                  \tag{5}
\]
The two descendants have dimension increments $1/2$ and $1$
as upper bounds. The second is alternating by the opposite
supercharge anticommutators.

First expand the angular average at $s$ through total dimension
$d+K$. The summation in Filtered multiplication (4), with the
total Hom differential as in Translation square §1, expresses
it as the common product plus a $D$-boundary of the stated
size and a local error of size $O(s^{K+1-\epsilon})$. In detail,
the annular homotopies are applied to the two closed lifts,
the nonpositive excess terms summed down to $s$ and the
positive terms summed from $s$ to zero. The difference of the
resulting constant part from the common finite part is a
filtered boundary in the smaller cut. This uses closedness
for $D$ including the simultaneous center derivative.

Join each relative direction to $-e$ by a shortest arc on the
sphere, measurably at the antipode. The change from that pair to
the specified pair is the $D$ variation of the line integral
with $I_{dx}\widehat A$ in the moving slot. Expand this integral
through $d-1/2+K$ in total dimension. The length is at most
$\pi s$ and the inserted dimension is raised by at most $1/2$.
Thus its excess-$i$ part has the prescribed size and its error
on fixed tests, also when varied by a charge or a translation,
is $O(s^{K+1-\epsilon})$. Move those variations back onto the
local expansion by the Ward identities. Average the resulting
identities and add the primitive at contact from (1).
This proves (2) on fixed tests.

Compare with a direct expansion of the fixed pair through
$d+j/2+K$ at each form degree. By separation the local
difference is $O(s^{K+1-\epsilon})$ in that cut. The direct
error satisfies the reflected estimate of Expansion, Theorem 3,
and the local difference satisfies (3) by its (30). Apply the
same argument to $H_i$ of the error in degree zero. The Ward
identity on the fixed tests gives the same coefficient precision,
now with the cut increased by $1/2$. This avoids applying an
unbounded operator to a small norm error. Finally $(I_v{\cal R})_0=0$
and $\{D,I_v\}=\partial_v$ give (4). No derivative of a
remainder with respect to its shape has been used.

## 3. Bounds on the far side of the plane

For any fixed list of point fields in a bounded set with minimum
pairwise distance $\lambda\le1$, the absolute expectation is
$O(\lambda^{-A})$ for some finite $A$ depending only on the
list. Indeed, choose a time axis making projections of all
differences at least $c\lambda$ in modulus. A union bound on
the equatorial strips gives $c>0$ for each fixed list length.
Apply Operators, Lemma 2 (24)–(25) and its ordered heat
representation with a third of the minimum gap on both sides
of each field. The rotated fields stay in bounded sets of
fixed finite cuts. The bound on a word norm follows by including
its reflection when the margin is at least $\lambda/2$.
This argument allows fixed detecting words and their variations
on the far side. In particular the power used for the far side
of (3) with two original exterior labels is independent of $K$.

There is a sharper statement needed when the far side itself
contains a local $P$ at distance comparable to $R$ from the plane,
$s\ll R$. With only fixed distant testers there its word norm
for a component of dimension $w$ before multiplication by its
coefficient is $O(R^{-w-\epsilon})$ up to a constant depending
on the cut. Square the norm and expand that field with its
reflection beside the testers. The identity coefficient has
the asserted bound by (30) and reflection. Every centered term
and the error obey it by Expansion (2). Hence the sum over
excess costs at most
\[
 C R^{-d+1/2-\epsilon}s^{-\epsilon}
                   \sum_{i\le K}(s/R)^i .
\]
The lower end of this finite sum is independent of $K$.
The power loss in the far side therefore stays bounded as the
inner order increases. The same argument applies to differentiated
primitives with the corresponding dimension increment.
