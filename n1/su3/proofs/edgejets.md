# Separate subtractions at measured sites and bonds

OpenAI Codex, 2027-01-01. E10.2. Use
[incidences](incidences.md), [hard](hard.md) and
[the incidence-set argument](../../research/overlap_adjoint_20261205/MeasuredEquations/jets.md).
We give both a fixed-degree jet calculation and a
single shrinking prescription whose definition does
not depend on a polynomial loss of the surrounding list.

## 1. Partial sums of contacts

Use any fixed number of microscopic equation rows
$I$ with a positive periodic physical gap $\delta$
between any two, and from every other polynomial
stencil and retained read in $Y$. Include the margins
of nulls §2 and extension §4. This is the intermediate
step at fixed resolutions before physical collisions
are restored. No gap to a measured site or bond is
required. Allow any fixed powers of $M=a_0/a$ in the
bare coefficients, any fixed profile derivative orders,
and use the whole measured polynomial of incidences (1).
The estimate is after the common vacuum division on
the selected side $d$, in variation on the graph and
permitted history reads.

With the parities of incidences §2 use the original
orders within every set. Define
\[
 \begin{split}
 \epsilon_J&=(-1)^{
  \sum_{i<j\in J}p_i\ell_j+
  \sum_{i<j,\ i\notin J,\ j\in J} r_i r_j},\\
 C_J&=\epsilon_J\,\omega T_J
           \left(\prod_{i\in J}P_i\prod_{i\in I\setminus J}R_i\,Y\right),
      \qquad H_A=\sum_{J\subseteq A} C_J .
 \end{split}
\]
Thus $C_\varnothing$ is the original measured
product and $C_A=\sum_{J\subseteq A}(-1)^{|A|-|J|}H_J$.
For every fixed $h>0$,
\[
   \|C_J-(-1)^{|J|} C_\varnothing\|_{\rm TV}\le C_h M^{-h},
       \qquad \|H_A\|_{\rm TV}\le 2^{|A|} C_h M^{-h}\quad(A\ne\varnothing).
                                                                    \tag{1}
\]
Apply incidences (5) and keep first just the terms
where each primitive acts on its own multiplier,
including its multiplication terms. Passing the
already formed $R_i$ gives exponent
$\sum_{i<j\in J}r_i\ell_j$. Restoring the original
order gives the second exponent of $\epsilon_J$
again. With the transpose sign the total reduces
to $|J|$ as in [the exterior test](../checks/incidences.py).
This gives the principal term with all measured
pairs unchanged.

For every other term truncate the chains of deletions
§3 to a sufficiently small fixed fraction of $\delta/a$
in range per occurrence. With fixed list size the
truncated terms have no first departure: a deletion,
including either end of a second deletion, must hit
within its own disjoint group. A differentiated
kernel must see its varied link. Each retained read
has been pulled back on only the needed history
after integrating the other normalized draws.
All changed terms thus have a tail bounded by
$C e^{-c\delta/a}$ in entry sums even after all
later derivatives. This reasoning retains the
coefficient of a letter deleted in a later operation.
Products of disjoint force factors in the density
use distinct faces, hence the bounds of hard §1.

More explicitly a fixed number of free indices costs
powers of $32(d/a)^4$, and each path derivative on
an occurrence uses a bounded generator of the triplet
or octet. Path lengths, stencil counts, sums over
widths and individual counting budget bounds in
births §1 are polynomial in $M$ at fixed side.
In particular each width has at most $(d/a)^4$
endpoints, coefficient at most its square budget
divided by the square root of its weight, and
the extra equation factor is $a^{-1/2}$ in (1)
of incidences. Noise and incident entries are
finite sums of products of these columns. Any
fixed number of shifts or marks on a transporter
of length $L$ costs at most a fixed power of $1+L$.
The remaining physical polynomial and the pullback
of a fixed retained list have polynomial site sums
by nulls §2 and extension §4. The exponential tail
therefore proves (1) by hard §1 and inclusion-exclusion,
also with bounded graph tests. The bounds on the
discrete sums precede any use of a smooth profile
at an elementary site. General physical joint tests
use a finite cover inside the margins.

## 2. Resolved terms

For each nonempty $J$ expand $C_J$ in the order
of incidences §2, retaining scalar pairs, sites of
unpaired columns, signs, placements, bond occurrences,
creation and deletion targets and the full common
test. Denote the resulting individual readings by
$U_\rho$. If a weak link derivative is present, use
the transpose **after** recording these choices.
At this point a root of such a derivative has no
force of its own by incidences (4), and a force
elsewhere is disjoint. The new marked occurrences
therefore satisfy hard §§1–3. In particular a
derivative on a fixed pair of local frames is a
sum of two integrable terms. For all resolved
records together
\[
 \sum_\rho\|U_\rho(\Phi_\rho)\|_{\rm TV}
    \le C M^B\sup_\rho\|\Phi_\rho\|_{C^k} .                         \tag{2}
\]
Here $k$ counts the actual physical test derivatives.
For (2) one only needs their evaluated values. A
finite difference may first be expanded with its
powers of $a^{-1}$ in $M^B$. The argument is exactly
the polynomial cost count of §1, now using hard
also for the individually differentiated placements.
It gives a fixed $B$ before any Taylor operation.
Smooth path observables may be resolved further
with their derivative norms, and a hard graph
test is left joint.

Set $b_*=\lceil y^2\rceil$. Discard from the
**subtraction only** records with a kernel entry
having two ends or marks farther apart than $b_*$
in lattice distance. Their sum in (2) gains
$C e^{-c b_*}$ by the marked-chain estimate,
even after the weak transposition. For the
remaining records choose for each $i\in J$ an
incident point $z_i$. For a measured ordinary
slot use its site. For $DC^{-1}f$, $b^tf$ or
$f^tBf$ use the endpoint of the measured column.
For a dotted path, placement, pair or hard test
use the differentiated bond midpoint. These
choices satisfy $|x_i-z_i|\le C a b_*$ for the
actual profile position. Use equal weights on
tied options as needed for discrete symmetry.

Here is why the same choices continue to exist
in (4) of incidences. A free index of an earlier
term is short-connected to an earlier root or
to a measured endpoint. In particular in
$\dot r^tX$ or $(C^{-1}\dot f)^t\partial$ the
old incidence is the differentiated bond but
the free index is at the measured endpoint.
In a new commutator a cross contraction must
meet one such index. A connection to an old
root would join disjoint neighborhoods. The
remaining case gives the new root the measured
endpoint as incidence. A new derivative either
marks an old short kernel, also excluded by
separation, or differentiates a transport or
other measured coefficient with its own bond.
Surviving indices from the new primitive are
short-connected to this new root. In product
terms a contraction can remove indices but
does not change the location of those left.
This proves the assertion inductively, retaining
already recorded incidences after a contraction.
Fixed bounded shifts on a difference profile
only change the constant. No smoothness in the
measured **site** argument is needed.

## 3. Two local descriptions of the subtraction

In a record at the short incidences replace the
already differentiated test in each selected root
by its Taylor polynomial at $z_i$ through order $m$,
using the short lift and AP transition. Hold
the addresses fixed under these derivatives.
Write $J_\rho^{(m)}$ for this product substitution,
zero on the discarded records. Taylor's integral
remainder with telescoping in the selected variables
gives
\[
 \sum_\rho\|(U_\rho-J_\rho^{(m)})(\Phi)\|_{\rm TV}
 \le C_m M^B(a b_*)^{m+1}\|\Phi\|_{C^{k+(m+1)|J|}}
              +C_h M^{-h}\|\Phi\|_{C^k}.                           \tag{3}
\]
The support margins need only be halved before
this argument. Thus at any fixed list one may
use actual distributions at the incidences with
$m>B+h$ to tolerance $O(M^{-h})$. This applies
also to any designated subcollection.

Here is a common finite-cutoff prescription for
all lists. Fix once a real radial Schwartz function
$\rho_0$ with smooth Fourier transform supported
in the ball of radius two and equal to one near
zero, using the transform of filter §1. For a
physical variable put $s=\sqrt a$ and smooth the
test in that variable by
\[
   s^{-4}\rho_0(\cdot/s)\chi_0(\cdot/a^{1/4})
\]
with a smooth radial cutoff one on the unit ball
and zero outside the double ball. Take its Taylor
polynomial at $z_i$ through $\lceil\log M\rceil$
evaluated at $x_i$. Denote this substitution by
$P_{x_i,z_i}$. Apply it to the same differentiated
test as in (3), holding all incidences fixed. Keep
the short-record criterion separately on each
participating kernel using $b_*$, assigning no
subtraction to the exponentially small long hits.
Equivalently a detached undifferentiated kernel
may be retained uncut since it is not needed to
locate an incidence. This convention acts only on
the hit and its own coefficient.

For every fixed $h$ this replacement differs from
the original evaluation by $C_h M^{-h}$ in a
fixed smooth seminorm. To see it omit the cutoff
in the smoothing first, using an extended chart
on the fixed lift. All nonconstant moments vanish
and the integral is one, so the smoothing error
is $O(s^l)$ in the corresponding $C^l$ norm for
every $l$. The absolute Taylor tail is bounded by
\[
   C s^{-4}\|\Phi\|_1
        \sum_{j>\lceil\log M\rceil}
              (C a b_*/s)^j/j!
\]
by Fourier support. For the restored cutoff
write the convolution in the translation variable,
so derivatives up to any **fixed** order can be
put on the test. For higher orders one may choose
$\chi_0$ with $\|\partial^\alpha\chi_0\|_\infty
\le C^{j+1}(j!)^2$, $j=|\alpha|$. For example
convolve a ball indicator with the normalized
radial bump $u(1-16|x|^2)$ of plateau §1 with
indicator radius $3/2$. The bump bound follows
by Cauchy estimates on complex polydisks of radius
$c(1-16|x|^2)$ at an interior point, retaining
half the real exponential and maximizing the
inverse powers. For $\rho_0$ the bound with a
fixed weight $(1+|x|)^L$ is
$C_L C^j(1+j)^L$ by differentiating its Fourier
integrand $L$ times. Consequently each restored
tail term of order $j$ is bounded by
\[
    C_L a^{(L-4)/4}(1+j)^L j!(C a b_*/s)^j\|\Phi\|_\infty .
\]
Indeed the omitted region starts at distance
$a^{-1/4}$ in the scaled variable, and each derivative
of the cutoff costs at most $a^{-1/4}\le s^{-1}$.
For $j\le\lceil\log M\rceil$ the sum is bounded
by $C'_L a^{(L-4)/4}$. Taking $L$ large proves
the claim. The operators are uniformly bounded
on fixed compact boxes in a fixed smooth norm
by the same estimates and commute with derivatives
in the other variables. Thus the product version
holds by telescoping at each fixed list size,
enlarging the derivative order if necessary.

With this prescription (3) holds to every fixed
inverse power in a sufficiently high fixed test
norm. Its support lies in a shrinking neighborhood
of the measured incidences, and (3) gives equivalent
finite jets directly on them at any specified
accuracy. No Taylor order in its definition depends
on an untouched spectator. Add the signed subtraction
on the literal side of (3) in incidences and remove
it from the corresponding hit, keeping each
microscopic equation exact. Equation (1) is unchanged
up to arbitrary inverse powers under each partial
completion by these subtractions. In particular the
individual renormalized measured hits tend to zero
in the sum of their variation norms. Neither their
bare values nor the counterterms alone need be small.
