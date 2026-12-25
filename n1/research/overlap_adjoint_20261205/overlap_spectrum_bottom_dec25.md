# The bottom of the actual singular list and the exceptional four-slot term

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D01.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 25 December 2026 UTC.
Use [separation (1)–(6)](overlap_spectrum_separation_dec25.md)
through **50a09dcc77f3d2e5800cd2cd21c77172cd142eb7**,
[exterior (1)–(5)](overlap_spectrum_exterior_dec25.md),
blob **fb94676393851a3b4e089dc5dd2e883c0c5c85b0**,
and [words §2](overlap_occupied_words_dec24.md),
blob **72170af7001bbbb355ebe1409d7f09eb4df5b1f1**.
Use fixed physical period and zero mass throughout.
All estimates of absolute coefficients divide by
$\mathcal Z$ after gauge integration. Write $Q$
for the polynomial chosen in exterior §2 with
$l=0$, $\gamma=a/Q$ and $\omega=\gamma^2$.
Use $Q'$ for a possibly larger fixed polynomial in
$1+y$, $y=x_N$. Constants may depend on the fixed
period and profile bounds.

## 1. Incomplete occupation

Use all coordinate rows together at multiplier
$\gamma$. Write $v$ for the resulting centered
coefficient vector. The singular heights $c$ in
$(0,1)$ occur in four-slot blocks, counted with
multiplicity even for coincident heights. Each
such block has one paired line of each chirality.
Put $s_c=\sqrt{1-c^2}$. From words §2, in the
norm of the vector the factor for the block is
$$
   (c^4+2\omega^2 c^2s_c^2+\omega^4 s_c^4)^{1/2}
                       =c^2+\omega^2 s_c^2 .
$$
Every zero line supplies just $\omega$ and every
matching line at one supplies one. Hence (3) of
exterior gives a positive integrated bound on
the **product** of these factors. In particular
if the positive interval $(0,u]$ has $t$ blocks,
$0<u\le\omega/4$, let
$$
              z=\frac{u}{\omega\sqrt{1-u^2}}<\frac12 .
$$
Under the original vacuum probability the event
$t\ge t_0$ has probability at most
$e^{C_0 V_0} z^{2t_0}$, since its vacuum
coefficient is at most $z^{2t_0}\|v\|$.
On singular fields that coefficient is zero.

Select the part of $v$ having $2k$ individual
slots from $(0,u]$. This is an orthogonal
projection on the exterior coefficient space.
Its norm is bounded by
$$
         \boxed{\displaystyle
           \binom{2t}{k}^{1/2} z^{2t-k}\|v\|},
                        \qquad 0\le k\le 2t .                       \tag{1}
$$
Indeed a selected match of a block costs
$\omega s_c$ in the coefficient and an omitted
one costs $c$. The reference upper product
using both matches on a block is
$\omega^2s_c^2\le c^2+\omega^2s_c^2$.
Every omitted match therefore saves $z$.
There are $\binom{2t}{k}$ orthogonal choices.
These estimates depend only on the rank and
the endpoint height. For a prescribed condition
on the **list** one can further project onto
that set of lists. The different lists are
orthogonal in the singular coordinate basis.
When evaluating against an exterior test,
sum the absolute values over lists by
Cauchy–Schwarz on the two orthogonal
decompositions. The test can first be
projected to the same number of low slots.
This statement does not require resolving
basis vectors at a multiple height.

## 2. Current pairs

For two current labels separated as in
separation §1 there are no diagonal
subtractions left. There is no contribution
on any singular field. Before its numerical
orientation and the physical $a^{-3/2}$
write a current as a fixed linear combination
of the rows $f$ of [local §1](overlap_spectrum_local_dec25.md)
with $h_v=F_p(v)/g$ times the spin profile.
By [inverse (6)](overlap_division_inverse_dec24.md)
the magnitude of an orientation is at most
$Q'a^{-1/100}$. On $(0,u]$ and for $u\le1/2$,
the absolute variation of the centered
contraction on **unscaled** $f,g'$ has bound
$$
           \frac{u}{\sqrt{1-u^2}}
               (\mathbb E_0\|fK\|^2)^{1/2}
               (\mathbb E_0\|g'K\|^2)^{1/2}.
$$
Here $g'$ denotes a row, $K=D^{-1}-1$
at invertible fields, and $\mathbb E_0$
uses the original vacuum. On each height
the singular value of $K$ is $s_c/c$,
so one can put its modulus on both rows
at cost $c/s_c$. Its phase is a partial
unitary, and $C^{-1}$ carries the conjugate
spectral space to the original one.
Use Cauchy–Schwarz across heights and in
the vacuum. By local (4) the actual
current-current bound becomes
$$
                  C_d Q'\,u\,a^{-3-2/100}.                        \tag{2}
$$
The notation $Q'$ absorbs the fixed products
of polynomials. This holds for every low
subpartition, including link-dependent ones
and arbitrary bounded gauge spectators.
For example every height below $a^{31/10}$
costs at most $C_d Q'a^{2/25}$ in total.
The sharp lower part can also be removed
from the smooth sum in separation (6) at
this cost, since $|b_\lambda|\le1$.

## 3. The two bilinears

For each bilinear the numerical two-form
$B_i$ on the microscopic one-particle space
includes the color sum and the coefficient
in separation (1). We use the Euclidean
exterior norm in the orthonormal coordinate
basis. For its skew matrix take the operator
norm in those same units. Since the form
is site diagonal,
$$
       \|B_i\|_{\rm op}\le C_d a^{99/100},\qquad
       \|B_i\|_{\wedge^2}\le C_d a^{-101/100}.                       \tag{3}
$$
The second estimate follows by counting at
most $C n^4$ coordinates. The component using
at least one slot from a subspace of dimension
$r$ instead has exterior norm at most
$C_d\sqrt r\,a^{99/100}$, by summing the
squared matrix rows in that subspace. A
four-form test is $B_1\wedge B_2$ with
the ordered signs fixed in insertions.
Its norm is at most $\sqrt6$ times the
product of the two exterior norms by the
six signed shuffles and Cauchy–Schwarz.

The single-scalar corrections for these
two insertions are bounded at fixed period
on the $C^4$ ball. To see this, first consider
the original centered one-bilinear integral.
Terms of charge two vanish by words (5).
The others have one plus and one minus slot
at a common site $x$. Invert all four axes
about that site, lifting the spinor by
$\Gamma$ with its seam transitions. Each
forward shift becomes the corresponding
inverse shift, while conjugation by $\Gamma$
negates each gamma matrix. Thus the
[original operator](measure_and_chiral.md)
is conjugated by this signed site and spin
unitary. The gauge product is unchanged,
$\Gamma^T C\Gamma=C$ and the spin lift,
site permutation on whole fibers and seam
signs have determinant one. The same-site
centered product gets one minus, including
with a change of spin frame since that sign
is squared. Its integral is zero. This uses
the inversion about **each** site separately
before summing its weight. The renormalized
one-point value is consequently just its
single-scalar correction, bounded by
[limits (3)](overlap_spectrum_limits_dec25.md).
An integrated cancellation has been used
only to bound a field-independent number.

Consider the event $t\ge1$. At four slots
one can have $k=0,1,2$ in (1). For now exclude
$t=1,k=2$. The integrated absolute contributions
to the marked four-slot coefficient satisfy
$$
 \begin{array}{c|c|c}
   k &\text{exterior size of the projected test}
          &\text{integrated bound}\\ \hline
   0 & C_d a^{-202/100}
         & C_d Q' a^{-602/100} z^2\\
   1 & C_d\sqrt{t}\, a^{-2/100}
         & C_d Q' a^{-402/100} z\\
   2,\ t\ge2 & C_d t\,a^{198/100}
         & C_d Q' a^{-202/100} z^2
 \end{array}                                                       \tag{4}
$$
In row two at least one bilinear has a low
slot and in row three both do. Use (3) with
$r=4t$, summing all distributions of the
slots and using the fixed shuffle constant.
In (1) restore $\gamma^{-4}$ and take the
supremum of the extra polynomial in $t$
against $z^{2(t-1)}$ or, in row three,
$z^{2(t-2)}$. Then integrate $\|v\|$ by
exterior (3). With one scalar the two-slot
bounds by the same calculation are
$C_d Q'a^{-301/100}z^2$ or
$C_d Q'a^{-101/100}z$. The two-scalar
term costs at most $C_d z^2$. All the
bounds include the event as well as
the list restriction. In particular they
cover terms having **no match** in the
small interval even on fields which do.

## 4. What survives on the event

On $t=1,k=2$ there is a single four-slot
block at height $c\in(0,u]$. All four slots
are used on it. Every other factor must be
the vacuum coefficient. Define (5) to be
**zero** unless $t=1$ and $\dim\ker D=0$.
Indeed a simultaneous exact kernel would
require further slots. On this support, in
the oriented basis of words §2 the value on
the two bilinears, before integration, is
$$
        -(1-c^2)\!
          \prod_{\substack{c'\ne c\\
                       \mathrm{other\ mixed\ blocks}}}(c')^2
          \ (B_1\wedge B_2)_{1234}.                                \tag{5}
$$
The component is evaluated on this block
with the spin orientation of words §2,
including whichever numerical sign is
used for each even source. Equivalently
use its two opposite-chirality matches with the
Pfaffian signs of separation (5). Such a match can
be internal to a mixed-chirality bilinear. The whole expression
is invariant under changes of paired basis
because the block's filled four-coordinate
coefficient occurs as a single exterior tensor.

For two bilinears, on the entire event $t\ge1$
the absolute integrated error from keeping
only (5) is at most $C_d Q'a^{2/25}$ if
$0<u\le a^{61/10}$. In fact
$z\le 2 Q^2 a^{41/10}$ there and
$41/10-402/100=2/25$. If each original
bilinear uses **two slots of the same
chirality** with the opposite choice on
the other bilinear, and there are no
single scalar corrections, each positive
match crosses the insertions. In row two
of (4) use a low slot in each bilinear.
Its last entry improves to
$C_d Q'a^{-202/100}z$.
For this test the whole error tends to
zero even at $u=a^{51/10}$, since
$2(31/10)-602/100=18/100$.
Choices of $u$ smaller still can depend
measurably on the gauge field. The same
event estimates apply with any bounded
spectator.

On the complementary event $t=0$ there can
still be four exact kernel slots. They are
kept. With four such slots the value is the
kernel top, with one plus sign per empty
plus line and one minus sign per filled
minus line, times the complementary vacuum
coefficient. With two rows the value there
is zero. None of these statements discards
the exact rank-changing terms in the
undivided integral.

Equations (1)–(5) distinguish partial
occupation, full occupation of a positive
quartet and exact saturation. The separate
integral of (5) has not been shown small.
The upper endpoints in (2) and (4) for
vanishing errors correspond to shrinking
physical windows of positive powers of $a$.
A bound uniform on $0<c\le a\delta$ followed
by $\delta\downarrow0$ would be stronger.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
