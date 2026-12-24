# Positive site coefficients with uniform dependence on the number of marks

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap C14.2, C17 and C18.
Li Botao, operator. OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [the marked step (1)–(3)](overlap_division_local_dec24.md)
through **01cb9e9be7ade5ba64f41aec9deacf628be7ad57**.
All parameters below are the unmarked real ones, with
the common target and sequences of [target §§1–3](overlap_division_target_dec24.md).
Take the delays and $L$ large enough for the estimates below
before selecting that target. The bound will have an explicit
terminal volume price.

## 1. The microscopic markings

Write $a=a_N$, $y_N=x_N$ and $b_N=b(y_N)$.
Distance is the periodic maximum distance, in fine units
unless a different lattice is specified. Use $X$ in source
order from [words (1)](overlap_occupied_words_dec24.md).
For a label $j$ at site $v_j$ with chirality $\sigma_j$
use the local operator
$$
       F_j=\sigma_j
       \sum_{\substack{1\le l\le3\\\mathrm{adjoint\ colors}}}
                    X_{v_j,\sigma_j,1,l} X_{v_j,\sigma_j,2,l} .
$$
The two spin coordinates here are the original ordered
partners in that chirality. This is a gauge singlet,
with charge two modulo four. Also allow a scalar label
at $v_j$ for the **indicator** that $v_j$ belongs to
the microscopic flag set of [startup §1](overlap_occupied_startup_dec24.md),
blob **71c4234fcddd2237c65bbe7ace0651e1700e4e4d**.
Thus an incident plaquette has chord greater than
$\tau(y_N)$. Take at most one flag label per site.
Let $m$ be the total number of labels and $q$ the
number of flag labels. Define
$$
 \mathcal I=\frac1{\mathcal Z}
       \int\left\langle\Omega_+,
       \prod_{\substack{1\le j\le m\\\mathrm{labels}}}
              F_j\,\Psi\right\rangle d\mu
$$
using the indicated scalar instead of $F_j$ for a flag.
Here $d\mu$ is the actual gauge product and $\mathcal Z$
the original single-field integral. At each field
this matrix element is nonnegative by
[square (1)](overlap_division_square_dec24.md), on
expanding the color sums. The same holds on any
sublist. More than three bilinears in one chirality
at a site give zero by antisymmetry, so we can
restrict to at most six per site.

In this proof choose
$$
 \varepsilon=10^{-9},\qquad \lambda=3-\varepsilon,\qquad \theta=3-2\varepsilon .
$$
These are exponents in the bounds only. Let $K$
be a sufficiently large fixed constant after $L$.
Give label $j$ a nonnegative integer $l_j\le N$,
zero for flags. For each $j$ with $l_j>0$ require
$$
     d(v_j,v_i)\ge K b_N L^{l_j}\qquad(i\ne j).                    \tag{1}
$$
Choose numbers $0<\omega_j\le1$. In the lattice
after $r$ steps write $v_j^{(r)}$ for the parent
iterated $r$ times. Suppose, with fixed $C_*$
and all $0\le r\le N$, that
$$
 \sup_z\sum_{\substack{j:v_j^{(r)}=z\\\mathrm{labels}}}
         \omega_j L^{\theta\min(r,l_j)-\lambda r}
                       \le C_* .                                    \tag{2}
$$
For some constants $c,C>0$, uniformly in depth, side,
positions, label count and data satisfying (1)–(2),
on the range of target (2) we have
$$
 \boxed{\displaystyle
  0\le\mathcal I\le
        \exp\{C_0 V_0-c S_{y_N}^{\,2} q\}
              (C y_N^{\varepsilon})^m
       \prod_{\substack{1\le j\le m\\\mathrm{labels}}}
                    \omega_j^{-1} L^{-\theta l_j}.}                 \tag{3}
$$
$V_0=n_0(i)^4$ and $C_0$ is allowed to depend on
the fixed target and vacuum deficit bound there.
For any one fixed period outside the volume
subsequence, take its corresponding deficit bound.
$C_*$ can be fixed in advance in the choice of delay.

## 2. Entry with raw microscopic words

Use one commuting variable with square zero per label.
For a bilinear multiply on the left of startup (1)
by $1+z_j F_j$, where $z_j$ is its label variable.
For a flag multiply the packing entry with assigned
set $J$ by the product of $1+z_j$ over flag labels
with $v_j\in J$. Exactly one assigned set contains
each actual flag. The coefficient of all labels in
the final scalar integral, divided by $\mathcal Z$,
is exactly $\mathcal I$. Start with the radii
$$
       R_j^{(0)}=y_N^{-\varepsilon}\omega_j
           \begin{cases}
              1&\mathrm{bilinear},\\
              \exp(c S_{y_N}^{\,2})&\mathrm{flag}.
           \end{cases}                                              \tag{4}
$$
In a startup group with $a'$ flags the increase
from the flag variables is at most
$2^{a'}e^{c S_{y_N}^2a'}$. Thus startup §4, with
its gain per **flag** before the grouping, bounds
the norm at each distinguished flag by
$C y_N^{-\varepsilon}\omega_j e^{-c' S_{y_N}^2}$ for sufficiently
small $c>0$. A distinguished flag entry already
hits its own site. The effect of all other flag
variables on the hit estimate of startup (2)
still allows the decreased exponential. These
conclusions include the final assigned sets after
merging and apply to the value estimates with
the original predicates.

For clarity on the first integration, the raw
bilinears need not first be expressed as two
projected letters of the independent fine
reference. Use them as a third list to the **left**
of both lists in [regions §2](overlap_occupied_regions_dec24.md).
These are canonical letters with the fixed spin
matrix of words (1). For each choice of color
their signed coordinates are distinct within the
third list or the product is zero. They anticommute
as centered letters. In [rectangular (6)–(7)](overlap_occupied_determinant_dec24.md),
blob **99ccc444c8cc938df7160bc6f07061d8c77ef898**,
their open rows are the unprojected argument
rows and their contractions use the indicated
order with no extra projection at a raw end.
The weighted sums are bounded by the same estimates
of [curved transfer §4](overlap_occupied_curvature_dec24.md),
blob **c538a7143c6f641ae5ad171ee5424b01d4a746b8**.
In the send bound specify the list among three
instead of two, increasing $b_L$ by a fixed
factor if needed. A canonical coordinate can be
accepted once in its specified list. This keeps
the bound $C L^{-3/2}$ per letter after the
choice of $h$. The raw vertex has one site, no
link argument and no good predicate. Keep the
tests on its open and contracted kernels and
the sector decisions in the main expansion.
On isolated regular terms both letters must
open. They have the derivative and position
bounds of inherited §2 with no argument
projection, by the same raw end estimate.
A failure of a remote test retains the kernel
at the incident seed with the hard protector.
The unmarked gauge partition and sign on all
the comparison words are unchanged. A product
of raw bilinears is the exponential of their
sum weighted by their square-zero variables,
so it has the exponential divisor used in the
tree estimate.

Consequently the first push has (2) of the
marked step with input allowances
$C_h y_N^{-\varepsilon}\omega_j$ at each label, where
$C_h$ includes $3h^2$ and the fixed one-site
cover cost. The weighted hit is small by
bounded site multiplicity and (4). This
argument uses no inverse or matching rank
at the original occupied state.
## 3. Changing the radii before the next step

After $r$ steps take
$$
 R_j^{(r)}=R_j^{(0)} L^{\theta\min(r,l_j)},\qquad
        u_j^{(r)}=C_h y_N^{-\varepsilon}\omega_j
                         L^{\theta\min(r,l_j)-\lambda r}.           \tag{5}
$$
We show that the two-array sum $U_j$ of local (1)
is bounded by $u_j^{(r)}$. In addition, the scalar
extracted in step $r$ is bounded by $u_j^{(r)}$
in the sum of terms containing $j$ even at the
**final** radii.

Here is the geometric estimate for both assertions.
The distance from a fine site to $L^r$ times its
iterated parent is at most $C L^r$ by the successive
centered cells. If a connected output support of
cover $n$ contains at least two labels, every
$j$ in it with $l_j\ge r$, $r\ge1$, is at
distance at least
$$
                    \tfrac12 K b_N L^{l_j-r}
$$
from the other labels at this level. The ball cover
uses radius at most $b_N$. A traversal of a spanning
tree of the cover meets the assigned centers of the
balls containing all labels in length at most
$C b_N n$, with the same bound if one goes out
to a marked site once at each of the separated
balls. Equivalently traverse just the centers,
starting and ending at the same one. In the order
of first visits, the distance to the next distinct
assigned center, using the first again at the end,
is at least $K b_N L^{l_j-r}/4$ for each of these
$j$. There are at least two assigned centers when
there is any such $j$. Hence
$$
           \sum_{\substack{j\ \mathrm{in\ support}\\l_j\ge r}}
                        L^{l_j-r}\le C n/K .                       \tag{6}
$$
Choose the output exponent $A>1$ in local (2)
first, then $L$ so $C_A L^{-3}\le L^{-\lambda}/2$,
then take $K$ large enough that the additional
radius charge on that support satisfies
$$
        \theta\log L
        \sum_{\substack{j\ \mathrm{in\ support}\\l_j\ge r}}
              (1+l_j-r)\le(A-1)n .
$$
Indeed $1+k\le L^k$ for integers $k\ge0$.
For these purposes the labels in the support
are those of the coefficient in question.
This proves that a multiple-label entry can
pass from the radii at $r-1$ to **all** final
radii using the spare exponent. For a singleton
carry the increase at this step only, namely
$L^{\theta\mathbf1_{\{l_j\ge r\}}}$ at label $j$.
An extracted scalar cannot have a single
bilinear label by charge. A single flag label
never increases.

For the smallness condition in local (1),
if a support hits a site $v$ and contains
the label $j$, its cover at the current
radius $b'$ is at least $d(v,v_j^{(r)})/(2b'+1)$.
Use half the exponent to sum this exponential
over label sites, bounding the remaining sum
at each by (2) and (5). The hit is at most
$$
                 C C_* C_h (1+b')^4 y_N^{-\varepsilon}.
$$
Since the current comparison coupling is
at most $y_N$, this is admitted with $u=\varepsilon/2$
after a common delay. This bound counts each
nonempty entry at least once and works also
for the exceptional array. With
$\varepsilon_{L,h,u}\le L^{-\lambda}/2$
in local (2), (5) follows by induction,
including the scalar estimate. This proof
uses a positive radius in every labeled norm.
Setting a variable to zero can just be done
by deleting its label at the start.

The sum of the extracted scalar costs at
final radii is at most
$$
 \sum_{\substack{1\le j\le m\\\mathrm{labels}}}
       \sum_{\substack{1\le r\le N\\\mathrm{steps}}}u_j^{(r)}
              \le C_h m y_N^{-\varepsilon}
                  \sum_{\substack{r\ge1\\\mathrm{steps}}}
                                 L^{-\varepsilon r}\le C' m .
$$
At level zero the sum over all remaining
nonempty coefficients at final radii is
at most $C_h m$, by summing (5) at $r=N$.
Apply [first boxes (1)](overlap_division_small_dec24.md)
with these additions. The regular label sum
exponentiates. In the packing discard the
disjointness restriction in the majorant
and use the exponential of the total
coefficient sum. The field-independent
marked factor costs at most $e^{C' m}$.
The whole integral with the unmarked $u_0$
removed has label norm at most
$\exp(C_{L,h}(1+x)V_0+C m)$. Pair with the
unit bra, divide by the lower bound in
target (2) and remove the product of final
radii (4)–(5). This gives (3).

## 4. Two choices of weights

For a list of $m\ge1$ labels with bounded
site multiplicity one may take
$\omega_j=m^{-13/50}$. To check this,
fix a parent and abbreviate
$h_j=L^{\min(r,l_j)}$ for its descendants.
Then
$$
          \sum_{\substack{j\\\mathrm{descendants}}} h_j^4
                        \le C L^{4r}.
$$
For $h_j>1$ balls of radii $h_j/4$ about
the original points are disjoint by (1)
and contained in a box of radius $C L^r$.
The remaining sites have bounded multiplicity.
Hölder's inequality gives the left side in
(2) at this parent at most
$$
         C m^{1-\theta/4-13/50}
                            L^{-(\lambda-\theta)r}\le C .
$$
For a sublist use the same weights and
lengths if desired. In particular, with
$d_j$ equal to one plus the distance to the
nearest other label, capped at $L^N$ (take
the cap for a lone label), for each bilinear
one can use $l_j=0$ or the largest allowed
integer through $N$. With the largest such
choice
$$
            L^{-\theta l_j}
                     \le (2 K L b_N)^\theta d_j^{-\theta}.         \tag{7}
$$

One can add a second family of labels in
groups of bounded size, with $\omega_j=1$
in that family. Suppose distinct groups
are at distance at least $a^{-1/100}$,
the total number of added labels is at
most $a^{-1/1000}$ and $L^{l_j}\le y_N$
on them. Require (1) across **both**
families, with no length requirement
other than $l_j=0$ on flags. For
$L^r<c a^{-1/100}$ at most one group
enters a fixed parent for sufficiently
small fixed $c$. At larger $L^r$ their
contribution at that parent is at most
$$
          C a^{\lambda/100-1/1000} y_N^\theta .
$$
This is at most one for sufficiently large $N$
at fixed $x$, since $y_N=x+N\ell$ and $a^{-1}=n_0L^N$.
Increase the onset in target (2) to include this
threshold independently of the side and the marks.
Thus (2) holds with the original $m$ in
the first family's weights, independently
of the size of the second family. In
(3) use the total count for the exponent
of $C y_N^\varepsilon$.

## 5. Arbitrary site letters

At the original sites take one chiral spin
and color coordinate per label, with any
external coefficient bounded in modulus by
one, and any fixed set of the flag events.
Use [square (3)](overlap_division_square_dec24.md)
with their joint indicator as multiplier.
For any one of the sublists on the right,
the paired coefficient is dominated by the
product of the corresponding color sums
in §1 inside the matrix element. Indeed
each whole choice is nonnegative, and using
the second spin coordinate first just
interchanges partners with one additional
minus sign. The two factors on the right
of square (3) can retain the original
$l_j,\omega_j$, as (1)–(2) pass to
subsets. Thus for $m'$ individual letters
in place of the bilinears and $q$ distinct
flag sites,
$$
 \boxed{\displaystyle
 \frac1{\mathcal Z}\int \mathbf1_{\{\mathrm{all\ flags}\}}
       |\langle\Omega_+,X_{i_1}\cdots X_{i_{m'}}\Psi\rangle|\,d\mu
 \le e^{C_0V_0-cS_{y_N}^2 q}
    (C y_N^\varepsilon)^{q+m'/2}
       \prod_{\substack{j\\\mathrm{letters}}}
           \omega_j^{-1/2} L^{-\theta l_j/2}
       \prod_{\substack{j\\\mathrm{flags}}}\omega_j^{-1}.}          \tag{8}
$$
The factor $2^{m'}$ from the assignments
is included in $C$. In using (8) one can
allow up to twelve individual coordinates
at a site. Sublists with more than three
complete pairs in either chirality there
have zero paired value. A repeated individual
coordinate in the original word gives zero.
Bounded changes of slot bases can instead
be expanded at the cost of a fixed factor
per letter. The empty product with no
flags has integral exactly one in these units.

The gain in (8) is for site letters before
summing their spatial profiles. The bound
still has the terminal factor $e^{C_0 V_0}$.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
