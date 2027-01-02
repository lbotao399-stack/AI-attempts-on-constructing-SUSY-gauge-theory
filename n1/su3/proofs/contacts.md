# Resolving a null field at every polynomial incidence

OpenAI Codex, 2027-01-01. Apply the
[finite detection argument §§1–4](../../research/overlap_adjoint_20261205/overlap_full_action_contacts_dec26.md)
to [many](many.md). This is a contact theorem for
the combined equation after subtraction. We distinguish
it from a limit for an individual measured-link hit.

## 1. Statement

Write $T$ for the extension with jetlimits (5), $I$
for the ordered ordinary list, and $V$ for a label
of top $\Delta_0$ in the separated null plane.
Use the enlarged label spaces of short §1. A test
derivative on a position is always performed before
any restrictions. For a lower reference use its
original column, with the triangular single-field
changes of short §1 for comparing outputs. No
change of a column inside a coincidence is implicit.
Take the complement to each null plane once, using
the invariant inner product under the finite signed,
charge and reflection operations by averaging. Include
both conjugate sectors for antilinear maps. Bars on
insertions denote subtraction of their actual means
with the identity on the remaining slots.

For any smooth compact joint test $\Phi$,
\[
 \omega(T(\overline O(V),O_I)(\Phi)W)=
     \sum_{\varnothing\ne J\subset I}
          \varepsilon_J\,\omega(T(C_A,O_{I\setminus J})(\Phi)W),
                   \qquad A=\{0\}\cup J,                            \tag{1}
\]
where $\varepsilon_J$ brings the indicated ordered
positions to the front. The exterior $W$ is as in
many §1, away from all projections of the active
support. In particular every other polynomial label
can be in $I$, with no such separation. With normal
derivatives $g_\beta$ of many §2 the diagonal map is
\[
 C_A(\Phi)=\sum_{|\beta|\le w_A-w_0}
      \overline O(c_{A,\beta};g_\beta)
      +\sum_{|\beta|\le w_A} n_{A,\beta}\int g_\beta(x)\,d^4x .
                                                                    \tag{2}
\]
The field coefficients are in the chosen complements
at top $w_A-|\beta|$. There is no numerical sum for
odd parity. All unused arguments remain in the test.
The coefficients are unique, multilinear and the same
in all larger lists. They have the combined input
residue modulo six and the simultaneous outer charge
conjugation law. Empty ranges contribute zero.

## 2. A finite system independent of the cutoff

Work first without bars, allowing $J=\varnothing$.
For the prospective field and number columns on each
$A$ choose a square matrix $P$ of limiting ordinary
expectations on **just these positions**, with
separated polynomial exteriors. To see invertibility
use tests $g(x)u^\beta\chi(u)/\beta!$ with $\chi=1$
near zero and supported within the exterior margin.
This isolates each normal coefficient. Subtracting
the test with empty exterior times the exterior mean
separates field columns by definition of the connected
null plane, and the empty exterior on $\int g=1$
then detects the number. So the original tests span
the dual. These are tests on ordered positions even
for repeated labels.

At the cutoffs use the same tests with ordinary field
evaluations and continuum integrals for the numbers.
By jetlimits and whole, $P_{d,N}$ converges to $P$
in the order of the two limits. Thus
\[
                       |v|\le 2\|P^{-1}\||P_{d,N}v|                \tag{3}
\]
in their tails. This permits a separate onset in $N$
at each large period. If there are no columns the
argument below only estimates the error.

## 3. Induction on the active set

Extract from the corrected exponential the single
power of the distinguished source. The coefficient
has the form $(\sum_{J\subset I} U_A+s_A)e^S$,
where the sum here includes the signed numbers $s_A$
for every $A$, with all sources still attached. Each
field term has (2) of many at top $w_A$. Every
number is of the mesh form (6) there, with derivative
order at most $w_A$ and polynomial price in $M$.
Indeed the original subtractions have their uniform
mesh by jetlimits §5, with Taylor order from extension
§3. For a singleton the subtracted profile is read
at the original site with no new derivatives. Its
individual jet coefficients have a polynomial bound
also before averaging. Test one site and jet using a
smooth monomial times a bump of radius $a_N/3$.
All fixed test seminorms cost a polynomial, and the
level and root sums in extension (2) do as well.

Process increasing $|A|$, adding all pending terms
on each $A$ before the next operation. They will
retain these properties. First restrict to list
$A$ alone with a separated exterior. Apply many (3)
to the pending field term. To complete its single
field parts subtract their signed singleton numbers
$s_A^{\rm single}$ from the pending scalar. Drop
the equation by the exterior estimate in many §1.
By many (5) only $-H_A$ remains from its error
insertion up to the small error. Thus the new number
is exactly
\[
                  s_A-s_A^{\rm single}-H_A .
\]
The orders fit (2). Replace the meshes by integrals
as in many §3 and change coordinates to the common
point and normal variables. All positive powers
of the common total derivative integrate to zero.
The resulting scalar coefficients and $c_{\beta,N}$
of many (3) form the vector $v_{A,d,N}$. Its
possible growth so far is polynomial in $M$.

Let $Y_{A,d,N}$ be the tests of §2 on the original
product on $A$ minus all **completed** proper incident
terms with their already determined coefficients.
By induction the latter are bounded and converge,
hence $Y_{A,d,N}$ is bounded and converges. The
estimates on that list give
\[
 |Y_{A,d,N}-P_{d,N}v_{A,d,N}|\le
                    C_{A,d}M^{-1/20}(1+|v_{A,d,N}|).              \tag{4}
\]
Here $K_N$ of many is at most a constant times
$1+|v_{A,d,N}|$. By (3) absorb the last term for
large $N$ at each fixed $d$. Thus the vectors are
bounded and have limits, since $P_{d,N}$ has an
invertible limit also at each sufficiently large
fixed $d$. Their final value is $P^{-1}Y_A$.
In particular the tests bound the coefficients
calculated on arbitrary profiles.

Now return to the larger list at these same $d,N$.

* Make each single field part in many (3) into the
  **completed** insertion on the remaining variables.
  Subtract the extra signed exponent terms so
  introduced. The singleton numbers were accounted
  for above. The other terms consume a nonempty
  unused set $B$. A field component of weight $w$
  and test order $l$ has $w+l+|\beta|\le w_A$.
  Its extra term therefore costs at most
  $C_\eta M^{w-4+l+|\beta|+\sum_{i\in B}(\Delta_i-4)+\eta}$
  by extension (2) applied with its actual reference.
  The analogous number has order at most $w_{A\cup B}$.
* On the equation apply many (1). Each term consumes
  one or two nonempty pieces of the unused labels
  and has (2) of many at the enlarged top because
  $K_N$ is now bounded. For a row projected to residue
  $q$, take the term consuming $B$ in residue
  $q+\sum_{i\in B} q_i$. Indeed expand the other
  inputs in charge components first. The original
  row pairs only to total spectator residue $-q$
  by occupied §1. On those components the indicated
  projection changes no expectation. On all others
  both projected expressions are zero. Thus no
  residue restriction depends on the unused labels.
* On the error insertion use many (5) **with the
  full remaining product**. Keep $-H_A$ in the
  number above. All other $-H_{A\cup B}$ consume
  nonempty $B$ and have the required field and
  scalar bounds. The scalar mesh replacements
  already used remain valid beside completed
  products by many §3.

Add pending terms in the combined source algebra
of many §1. Each new term is on a strictly larger
set. No discarded expectation error is reused
as an operator estimate. This finite induction
proves the uncentered identity with error
$C_{d,\Phi,W} M^{-1/20}$. It uses exactly the
same steps on any sublist containing 0. Every
operation on a joint test is continuous in some
fixed higher test norm by many §3. Thus the two
successive limits give the asserted uncentered
identity.

## 4. Numbers and representatives

For $A=\{0\}$ the complement coefficient is zero
by the separated null property. Its only number
is the actual mean per unit integral by translations.
Subtract this term on both sides. For each larger
$A$ move the mean of each field of (2) into its
number. This gives (1) by linearity, also when other
labels are centered. A constant slot factors out of
the entire product and has no incidence. Uniqueness
by (3) in increasing set size gives independence of
the tests, multilinearity and all discrete symmetries
and permutations of the ordinary slots. In particular
the two chiral residues or the two cubic invariants
have never been identified.

For bounded approximating null vectors in nulls (3)
with the required iterated limit, continuity on
the finite label spaces and nulls (8) identify
(1) with the combined microscopic variation and
counterterms after centering. It is not necessary
to take a separate limit of each unrenormalized
term. Formula (1) concerns a chosen first equation
and the contacts of polynomials, including any
further equations among the ordinary labels.
