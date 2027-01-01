# Normal forms for the physical higher liftings when the chiral square is nonzero

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. Use [Chiral contraction](chiral-contraction.md)
on the selected SU(2) physical family, including all its hypotheses,
and assume $\xi\ne0$. Use the finite support at each left weight
given by the first-page ray bound in [Tower](tower.md). The
algebraic conclusions below use the following inputs only.

* After filtered elimination the complex on $E$ has a differential
  with drops $4j$ in $N$, $j\ge1$, from weight $n+1/2$ to $n$.
* Multiplication by the mass is represented by a filtered chain
  map $A$ with shifts $2-4j$, $j\ge0$, preserving $n$. Its
  square is homotopic to $\xi$ with the filtration bound in
  [Chiral contraction (3)](chiral-contraction.md).
* $d_1$ is exact on $K=\ker S_0/\operatorname{im}S_0$,
  with $S_0$ the leading action of $A$.

We classify the differential up to filtered changes of representatives
that respect the leading mass action. The result does not identify
a particular contact representative for the **higher** mass action.

## 1. The possibilities

Use one fixed opposite-spin multiplicity space throughout.
In suitable homogeneous leading bases write $z_+=S_0 z$ and
$y_+=S_0 y$ on a two-element column. The full minimal
differential is the direct sum of the following blocks, with
ordinary exact pairs already removed. The number $b$ is the
grade of $z$, which has left weight $n$. The sources have
weight $n+1/2$. A displayed $d_j$ is the first surviving
differential on the indicated source, with all lower
eliminations understood.

| length in powers of the mass | target grades | source grades in increasing order | nonzero arrows |
|---|---|---|---|
| infinite | $b,b+2$ | none | none |
| $1$ | $b$ | $b+4$ | $d_1 y=\xi z$ |
| $2j,\ j\ge1$ | $b,b+2$ | $b+4j,b+4j+2$ | $d_j y=\xi^j z,\quad d_j y_+=\xi^j z_+$ |
| $2j+1,\ j\ge1$ | $b,b+2$ | $b+4j+2,b+4j+4$ | $d_j y=\xi^j z_+,\quad d_{j+1} y_+=\xi^{j+1} z$ |

For length one $S_0$ kills both states and neither is in
its image. In all other rows target columns, and source
columns when present, are free over the dual numbers with
generator $S_0$. Only the infinite row gives final classes.
If the lower-source coefficient of a two-arrow block is
changed by a common change of source units, the upper one
changes by the same factor. In the staggered row the
upper-to-lower coefficient ratio is **$\xi$**, when the
upper units on both sides are fixed by $S_0$. The powers
shown for the individual coefficients use bases constructed
in §4. They do not give the coefficient on an independently
prescribed microscopic word.

## 2. Retaining the physical filtration

Use a parameter $t$ of grade four and left weight zero,
and on the free graded $\mathbb C[t]$-modules
$C_n=E_n[t]$ put
\[
 D=\sum_{j\ge1} t^j D_j,\qquad
 A(t)=\sum_{j\ge0} t^j A_j,\qquad
 H(t)=\sum_{j\ge0} t^j H_j .
\]
Each subscript records the drop from the indicated leading
shift of $0,2,4$, respectively. $D_1=d_1$. The other $D_j$
are the entries before passing to any further page. These
are polynomials on each input since the grades are bounded
below. The actual filtered identities give
\[
 D^2=0,\quad [D,A(t)]=0,\qquad
             A(t)^2-\xi t=\{D,H(t)\}.                              \tag{1}
\]
Indeed all compositions with the same grade loss use the
same power of $t$. The scalar is four grades below the
leading square. The opposite-spin decomposition is legitimate
since all three maps respect it.

Consider the homology
\[
       M_n=H_n(C,D)=Z_n/B_n,\qquad Z_n=\ker D|_{C_n},
                     \quad B_n=D C_{n+1/2}.
\]
It is graded by $N$. By (1) it is a module over
$\mathbb C[t,x]/(x^2-\xi t)=\mathbb C[x]$ with $x$
acting by $A(t)$, of grade two. This assertion is on the
homology before setting $t=1$. It requires no strict
choice of $A(t)^2$ on the complex. The module is finitely
generated since the free module at fixed weight has finite
rank over $\mathbb C[t]$. The graded elementary divisor
decomposition gives homogeneous strings starting in grades
$b$ and of lengths $a=1,2,\ldots,\infty$. For example this
decomposition follows by homogeneous elimination over
$\mathbb C[x]$: in a homogeneous relation matrix every entry
is a scalar times a monomial. A smallest exponent divides
every nonzero entry. Clearing its row and column uses only
homogeneous changes, and induction splits the remaining
presentation. A zero generator after elimination contributes
nothing.

Restrict a string back to $\mathbb C[t]$ using
$t=x^2/\xi$. For finite $a$ the string on $z$ has
$t$ length $\lceil a/2\rceil$ and the one on $xz$
has length $\lfloor a/2\rfloor$. Omit a zero length.
For infinite $a$ both have infinite length. At this
point just counting the resulting lengths would leave
a possible extension at $t=0$.

## 3. Why adjacent weights cannot hide a nonsplit extension

Set $\mathcal A=\mathbb C[x]/(x^2)$. Specializing the
complex at $t=0$ makes its differential zero and gives
an exact sequence of graded $\mathcal A$-modules
\[
  0\longrightarrow M_n/tM_n\longrightarrow E_n
      \xrightarrow{\ \delta\ } M_{n-1/2}[t]\longrightarrow0,       \tag{2}
\]
where $[t]$ denotes the kernel of multiplication by $t$.
The last space is given a grade shift up by four. Explicitly
lift a source $y$ and take $\delta y=[D y/t]$.
Changing the lift by $t$ times a vector adds a boundary.
Conversely $tz=D y$ is exactly the condition for a cycle
class to be hit. If $D y/t=D v$ then $y-tv$ is closed,
which proves exactness in the middle. A closed lift in
$t C_n$ belongs to $t Z_n$ by torsion freeness, giving
the injection since $B_n\subseteq t Z_n$. All maps
commute with $x$ since $A(t)$ is a chain map.

On the first term of (2) every string except length
one gives a free $\mathcal A$ column. On the last term
every finite string of length at least two gives the
two last consecutive powers of $x$, again free. Write
$P_n$ for the space of length-one generators of $M_n$.
It occurs on both ends of the construction, at weight
$n$ in the first term and $n+1/2$ in the last term
with the shift. Free columns in the last term split by
lifting their lower generators and taking their $x$
images. For a singleton in the last term lift it to
$y\in E_n$. Then $S_0 y$ is in the first term and is
killed by $S_0$. Its free-column part is an image
there, so can be removed by changing the lift. Its
remaining component is independent of the lift. Thus
the sole possible extension is given by homogeneous maps
\[
                          f_n:P_{n-1/2}\longrightarrow P_n
\]
where the source shift in (2) is understood and $S_0$
adds two more grades. Taking the kernel modulo image of
$S_0$ on (2) now gives, as vector spaces,
\[
               K_n\simeq \operatorname{coker} f_n
                                   \oplus\ker f_n .                \tag{3}
\]
This splitting need not be canonical.

The map $d_1$ on $E_n$ is the composite of $\delta$,
the natural map from $t$-annihilated homology to homology
modulo $t$, and the injection at the next weight. This
follows by taking $D y/t$ modulo $t$. In (3) it vanishes
on the first summand and is precisely the natural map
\[
             \ker f_n\ \longrightarrow\
                    P_{n-1/2}/\operatorname{im} f_{n-1/2}
\]
on the second, with output in the first summand of
$K_{n-1/2}$. Indeed for $p\in\ker f_n$ the last term
can be taken to be the actual length-one representative.
Changing the input lift by the first term does not change
$d_1$. Exactness on $K$ forces this natural map to be
an isomorphism. Hence
\[
          P_{n-1/2}=\ker f_n\ \oplus\ \operatorname{im} f_{n-1/2}.
\]
The weights of $E$ are bounded below by the jet count
$2n=N-r\ge0$. Since the length-one generators inject
via (2), the same lower bound holds for the $P_n$.
Induction from the lowest weight gives $f_n=0$ for
every $n$. This is where the three-mass comparison enters
the classification. A square relation only on the final
states would not justify this step.

## 4. A basis of actual filtered representatives

Choose a homogeneous cycle $z$ for the start of each
string. For length at least two, including infinite
length, take $z_+=A(t)z$. These are a basis of
$Z_n$ over $\mathbb C[t]$. Indeed they are a basis
modulo $t$ by (2) and $B_n\subseteq t Z_n$. They
generate by descending induction on the grade and
are independent by dividing a putative relation
by its lowest power of $t$. Within this basis the
boundaries have the diagonal generators specified
by the two $t$ lengths in §2.

For length one take $D y=\xi t z$. One may add a
closed lift to $y$ so that $S_0$ kills its reduction,
by the vanishing of $f_{n+1/2}$. For length $2j$ choose
$D y=\xi^j t^j z$ and $y_+=A(t)y$. For length $2j+1$
with $j\ge1$ choose
\[
       D y=\xi^j t^j z_+,\qquad
       y_+=A(t)y-\xi^j t^j H(t)z .                                 \tag{4}
\]
These preimages exist at exactly the stated grades
by homogeneous projection. In the last case (1) gives
\[
       D y_+=\xi^j t^j\big(A(t)^2 z-D H(t)z\big)
                            =\xi^{j+1}t^{j+1}z .
\]
In particular the correction in (4) does not alter
$S_0 y$ modulo $t$. It cancels the part of the square
which is only a homotopy. Simply taking $y_+=A(t)y$
can leave an extra term of the same order as the
arrow being calculated.

These chosen sources project to a basis modulo cycles
since their images form a basis of the boundary module.
Together with the cycles this gives the asserted basis
at every weight. The leading changes commute with the
action of the mass in the sense that in the resulting
basis its leading matrix is exactly the displayed
$S_0$. Evaluate at $t=1$ to obtain an invertible filtered
change on the original minimal complex. The homogeneous
inverse over $\mathbb C[t]$ also respects the filtration.
The construction is compatible with enlarging a cut:
use the same basis and retain its vectors whose original
grades are in the cut. At a temporary top edge some
targets will still be awaiting their sources.

## 5. What can be read at a finite cut

At a fixed weight let $h(b,c)$ be the rank from grade
$b$ of $M_n$ to grade $c$ of $M_n$ by $x^{(c-b)/2}$,
for $c\ge b$ of the same parity. Below the lowest
grade use zero. The number of strings beginning
at $b$ of length exactly $a<\infty$ is
\[
 \begin{split}
  &h(b,b+2a-2)-h(b-2,b+2a-2)\\
  &\hspace{12mm}-h(b,b+2a)+h(b-2,b+2a).                           \tag{5}
 \end{split}
\]
Indeed the first difference counts those present at
$b+2a-2$ born at $b$, and the second subtracts those
still present one step later. Infinite strings are
counted by the stabilized first difference as $c$
increases. In fact a finite string ending at grade
$c$ requires a source of grade $c+4$ by the table.
Thus the largest possible source grade at weight
$n+1/2$ gives a finite stopping bound. At $n=0$
one includes the unit.

In physical coordinates $(M_n)_b$ is the homology
of the grade-$b$ part of the homogenized complex.
Equivalently take the filtered cut through $b$,
keeping at each weight just the input grades
congruent to $b$ modulo four. This is the appropriate
charge component at that weight. Evaluation at $t=1$
is bijective on this homogeneous part since the missing
power of $t$ is determined by the grade. The action
of $x$ is multiplication by the physical mass into
the cut two higher. Two successive steps are $\xi$
times inclusion into the cut four higher. Hence the
rank tests in (5) need at most one multiplication
beside filtered charge matrices. For a map $F$
between two such cuts the induced rank is simply
\[
       \dim(F\ker q_{\rm in}+\operatorname{im}q_{\rm out})
                                  -\dim\operatorname{im}q_{\rm out},
\]
with the boundaries from the next weight included.
These are limiting physical matrix tests, for example
with [Lift ranks](lift-ranks.md) and the sphere action.
No numerical tolerance is implicit in an exact rank.

Only length one contributes to the quotient $K$.
Thus the multiplicities of the isolated first arrows
are already fixed by Chiral contraction (5). In
particular if the graded mass action vanishes on
all positive weights, no positive-weight survivor
or higher lifting is possible, under the stated
hypotheses. For a nonzero action, every surviving
column or lift beyond the isolated ones consumes
a full pair at its target.

At weight four when $S_0 C_4$ spans $Z$ and
$S_0 U$ spans $V$, the only possible finite string
using that target pair is length two. A longer
one would require a source above grade sixteen
by [Above four §3](above-four.md). The infinite
alternative remains open unless a nonzero
lifting is detected. In particular the normal
form does not measure $X^2$ or prove confinement.

[Finite checks](test_np_mass_strings.py) include the
homotopy correction in (4), reconstruction from cut
ranks, and nonsplit extensions when the exactness
hypothesis is removed.
