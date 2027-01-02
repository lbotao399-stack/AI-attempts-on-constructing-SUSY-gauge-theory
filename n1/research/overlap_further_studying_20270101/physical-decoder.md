> **Archived draft, 2 January 2027.** Physical conclusions and self-assessments are withdrawn pending verification. See the [scope audit](AUDIT.md) before using this note.

# Recovering the top physical coefficient from the merged readings

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. We use the actual four-AP columns
of [Matched powers](matched-powers.md), with the physical
quotient and compact corrections of [Dual probes](dual-slots.md).
We show that the linear map left over in
[Selected lifts (6)](selected-lifts.md) has the necessary
order property when **reading the top**. The statement
uses all weights of the singleton tests. Knowing the
product on a finite list of generators would not give
this conclusion.

## 1. A map on the complete unrestricted jets

Write $A,B,\pi$ as in Dual probes §1. Use completed
outputs in weight. Call a kernel at size $a$ admissible
here if on all unselected letters it acts by the
specified homomorphism and
\[
                         k+l\le 3a                                 \tag{1}
\]
on the selected $k$ inputs and their $l$ outputs.
All kernels may have arbitrary color contractions
compatible with simultaneous color rotation. They
will be needed only on invariant inputs. We use
the two sizes with estimates $O_*(g^a)$ on fixed
lists and errors $O_*(g^3)$.

For each $u>0$ take the actual linear decoding
from the positive rows through $u$ of the merged
polynomial in Selected lifts (6). Specifically
apply the first two matrix factors on the right
there, invert the true tuning matrix of the
output with a smooth unit bump with moments zero
to the working order, pass to physical coordinates
and read weight **exactly** $u$. Use the equivariant
coordinates before the free cancellation. Extend
this map by zero on the scalar input. For $u=0$
take the identity on numbers. With the indicated
domain restrictions these maps assemble to
\[
              C:\widehat A\longrightarrow\widehat B,\qquad
              C_{u,v}=0\quad (v>u).                                \tag{2}
\]
If a positive cut has no positive invariant output,
take its row zero. Each component is bounded by
$\mathfrak p$ by Selected lifts §4. Make the choices
of the bump independently on each finite cut or
use one for any fixed finite set with enough
vanishing moments. At $u>0$ removal of a constant
from the physical output has no effect on this
row. The row at $u=0$ uses (5) there, **not**
the coordinate of the constant in a fit also
containing positive weights.

**Proposition.** The leading part of $C$ is $\pi$.
Through the two sizes its changes satisfy (1)
with unchanged map $\pi$. One only uses
nonnegative weight shifts in this assertion.
The constants and the remainder estimates have
the fixed-list meaning of Dual probes §1.

## 2. What is known by translating just one physical field

Apply the rule of Matched powers to a single
unrestricted word of weight $w$, at displacement
$y$ from the fixed center. Denote the resulting
distributional map into $\widehat A$ by
\[
                F(y)=t_y+F^1(y)+F^2(y),\qquad
                t_y=e^{y\cdot\partial}.
\]
The changes satisfy (1) relative to $t_y$. In
particular the scalar is kept by this convention.
On $u\ge w$ we have
\[
            (C F(y))_{u,w}=P_{u,w}(y)+O_*(g^3),                     \tag{3}
\]
where $P$ is polynomial in $y$ on this block and
$P_{w,w}(0)$ is the top projection of that physical
word. For $u>w$, $P_{u,w}(0)=0$.

To check (3), integrate the fused reading against
a fixed smooth center test $f$ in physical units.
The singleton gives the original column with test
$f(\,\cdot-y/M)$. Expand the test, moving derivatives
to the output column. In mesh units the derivative
matrix is bounded and raises weight by at most
one. For each fixed component of physical
weight $v$, only order $u-v$ needs to be kept
at the top. To see this cut the Taylor expansion at that order on its
weight-$w$ part, at $u-v$ on each lower component
of physical weight $v$, in a **fixed filtered
physical basis**. The rest costs $M^{-u-1+o(1)}$
against fixed exterior tests by the forward weight
estimate of Filtered charge (3). A component of
lower physical weight in the moving column could
a priori also reach the top after taking additional
derivatives. In this description one must therefore
include all those terms in $P$, as follows.

Write the moving column as a sum of fixed basis
vectors $e_v$ with coefficients $b_v$ of order
$M^{-v+o(1)}$ in point-field units. If $L_u$
reads the weight-$u$ coordinate on the physical
cut in the moving units, use
\[
 P_{u,w}(y)=
 L_u\left(\sum_{v\le w} b_v
         \frac{(y\cdot\partial_{\rm ph})^{u-v}}
                    {M^{u-v}(u-v)!}\,e_v\right).                   \tag{4}
\]
Here $\partial_{\rm ph}$ is the physical derivative
and the notation allows several vectors at any $v$.
The formula uses $L_u$ killing the smaller cut,
with norm $M^{u+o(1)}$. The actual coefficient
calculation with a bump in (2) agrees with this
polynomial up to the required error: the remainder
of Local flux (3) is $O(M^{-u-1+1/40})$ in fixed
tests and the output bump can be removed by the
vanishing moments as in One chart §3. Take the
finite separating tests for this output cut before
applying $L_u$. Then use (6) of Selected lifts,
with its $O_*(g^3)$ error. This proves (3).
The zero row on a constant input is just the
unit rule. Formula (4) shows why only the value
at $y=0$ will be needed from the physical Taylor
polynomial. In particular we do not identify
all its coefficients with homogeneous derivatives
of the moving column.

## 3. Two order facts for the unrestricted alphabet

First, [Invariant order, Theorem 1](invariant-order.md)
holds for the one-input homomorphism $\pi:A\to B$
in this setting at fixed weight shift, with order
defined by its signed differences. Here $A,B$
are **both** color invariant algebras. To check
the extension, on the raw alphabets split each
homogeneous one-letter space as a section of
the free quotient plus equation letters, sent
to zero. Include eight disjoint triples of even
section jets of the curvature, possible by taking
enough derivative orders. They have independent
images. On the open chart of any such frame
the invariant coordinates on all input letters
are the same Gram and frame dot coordinates
as in §2 there. At an equation letter $v$
the variation of $X^t v$ at $\pi$ is just
$\pi(X)^t \dot v$. This is onto and injective
in that letter, so no additional infinitesimal
kernel is present. The only remaining kernel
is the three rotations of the section frame.
The eight determinant images involve disjoint
sets of independent even output variables.
Thus the same regular sequence calculation,
local resolution of length at most three and
gluing work verbatim on the raw output.
Recover operators by descending the symbol as
in §3 there and keep the prescribed weight
and length shifts. This proves the extension.

Second, decompose a one-input correction by
length shift $b$, now counting **all** letters,
not only the even ones. To obtain (1) at size
$a$ it suffices to prove relative order at most
\[
                 m_a(b)=\left\lfloor(3a-b)/2\right\rfloor           \tag{5}
\]
when $|b|\le3a$, and zero otherwise. Indeed
a selection at this shift has $l=k+b$ and
$k\le m_a(b)$. The lifting argument retains
the shift since $\pi$ is length preserving on
nonzero images. It applies also to shifts
where some of these arities cannot occur,
in which case those kernels are zero.

Use the coefficient algebra $\mathcal B$ of
[Slot transfer §2](slot-transfer.md) with
$R=\mathcal B/g\mathcal B$. Bounds (5) are
tested in $R$ after division by the given size.
A lift of the kernel coefficients to $\mathcal B$
then reproduces the operator with one more
power of error. All assertions in the proof
of (5) reduce to linear equations with finite
rows, as in that note. In particular one may
work with one family of kernels on all input
weights, one nonnegative shift at a time.
The same observations apply to the differences
of a distribution, tested on each fixed smooth
test prior to passing to $R$.


## 4. Specializing a distribution twice

Modulo $O_*(g)$, (3) reads $C t_y=P$ on $u\ge w$.
For each such pair both terms are polynomials
of bounded degree there. One can take the value
at zero by a fixed smooth test dual to constant
coefficient in the finite polynomial space.
By Dual probes §§2–4 this gives $C=\pi+O_*(g)$
on (2), also for $u>w$ where the right side
at zero vanishes. The zero row is fixed.

Write $C=\pi+E$ for now. In the size-one calculation
reduce (3) modulo $O_*(g^2)$, obtaining
\[
     (E t_y)_{u,w}+(\pi F^1(y))_{u,w}
            =(P(y)-\pi t_y)_{u,w}
                                    \pmod {O_*(g^2)} .              \tag{6}
\]
Divide by $g$ and work in $R$. The divided polynomial
on the right is defined there since its coefficients
are bounded in $\mathcal B$ after division, by (6)
tested against a dual polynomial basis. The first
term is polynomial. Thus $\pi F^1(y)/g$ satisfies
the nonnegative-shift polynomial condition of
[Punctured jets §1](punctured-jets.md). At length
shift $b$ its order relative to $e^{y\cdot\partial}\pi$
is bounded by $m_1(b)$ by Matched powers (or it
vanishes for $|b|>3$). Apply the lemma before
specializing at zero. As its proof uses only
finitely many larger tests per coefficient,
the estimates on any such finite list suffice.

At zero the right side of (6) on $u=w$ is the
change of the top projection. It satisfies (5)
at size one by Dual probes, and on $u>w$ it is
zero. Therefore $E/g$ in $R$ on every nonnegative
shift obeys (5). By §3 choose a lift $C^1$ of
size $O_*(g)$ with (1), with no negative shifts.
Now $E'=C-\pi-C^1=O_*(g^2)$.

At the second size the two terms besides $E't_y$
on the left are
\[
                 \pi F^2(y)+C^1 F^1(y).                            \tag{7}
\]
The right side is $P-\pi t_y-C^1t_y-\pi F^1(y)$.
The last summand here need not be polynomial with
the next precision. We detail the extra step needed
to avoid using that stronger assertion.
Keep the two sizes together. In the vector space
$\mathcal B/g^2\mathcal B$, after division by $g$,
use the equation
\[
  E t_y+\big(\pi F^1(y)+\pi F^2(y)+C^1 F^1(y)\big)
           =P-\pi t_y\pmod {O_*(g^3)}                              \tag{8}
\]
on the same range $u\ge w$. Terms involving $E'F^1$
are now negligible. The parentheses have order at
most $m_2(b)$ at length shift $b$, with the same
unchanged translation followed by $\pi$. For
the composition, each selected input to $C^1$
is either an active output of $F^1$ or an unchanged
letter on which one expands its Taylor series.
Each reuse saves two slots and the untouched
letters still undergo their complete Taylor
translation. The apparent truncation at total
intermediate weight $u$ imposes no further
restriction: $C^1$ uses **only nonnegative shifts**,
so it already kills every intermediate weight
above $u$ in this row. Similarly, all its entries
are the same family of kernels independent of
the requested top row. Multiplication of
distributions is not needed, since $C^1$ is
a matrix of numerical coefficients. At a fixed
output weight all Taylor sums in this argument
are finite.

The parentheses in (8) divided by $g$ satisfy
the polynomial condition over the larger vector
space, by the first term and the right side
of (8). Apply Punctured jets again, now with
$m_2(b)$, and use Dual probes on the right at
zero with both sizes. It follows that the
differences of $E$ above this order vanish
modulo $O_*(g^3)$, as do its components with
$|b|>6$. The same differences of $C^1$ vanish
identically. Subtract and divide by $g^2$.
Thus $E'/g^2$ in $R$ satisfies (5) at the second
size. The lifting of §3 gives $C^2$ with (1).
This proves the proposition. No estimate on the
next error of an individually chosen first-size
distribution was used.
