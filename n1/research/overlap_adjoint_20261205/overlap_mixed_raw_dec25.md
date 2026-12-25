# Restoring the contacts in a word with arbitrary output slots

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D02.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 25 December 2026 UTC.
Use [equation (1)–(4)](overlap_mixed_equation_dec25.md),
[local (4)](overlap_mixed_local_dec25.md) and
[paths (2)](overlap_mixed_paths_dec25.md) through
**a902ce106b472640144f2e81a30c7c5da21ce237**.
The physical period is fixed, or the stated period
onsets are used. Put $\varepsilon=10^{-9}$
as in [hybrid (3)](overlap_spectrum_hybrid_dec25.md).
Estimates in this note are for each fixed degree.
The complete exterior polynomial is used at each cutoff.

## 1. Orders and contacts

Let $\xi,\eta$ be the equation and ordinary source
lists of [joint (1)–(2)](overlap_division_joint_dec24.md),
enlarged as in [contacts §1](overlap_spectrum_contacts_dec25.md).
The elementary equation rows are $F$ before $D$,
the ordinary rows $\sqrt a V$ before adding any noise.
Use $\zeta$ last, on **all** the $B_t\lambda$ slots.
Keep the equation self subtraction throughout and
all births on the actual measured fields. Let
$\mathcal Y$ in coefficient coordinates be (4) of
[combined](overlap_division_combined_dec25.md),
blob **6fbfd53078d21ae581c696f773d0260f59936f66**.
Then the polynomial for unmodified ordinary fields is
$$
 \boxed{\displaystyle
 \widetilde{\mathcal Y}=
 \exp\left\{\xi^T F C^{-1}B_t^T\zeta+
       \sqrt a\,\eta^T V C^{-1}B_t^T\zeta+
                  \tfrac12\zeta^T B_t C^{-1}B_t^T\zeta\right\}
           \mathcal Y .}                                           \tag{1}
$$
Indeed in [insertions (2)](overlap_division_insertions_dec24.md)
stack the ordinary rows including $B_t$ in this order.
The two off-diagonal terms in the half form are equal
by skew symmetry and the interchange of odd variables.
The large ordinary row list adds no noise and sees no
equation noise. Formula (1) is an identity of undivided
Berezin integrals, also when $D$ has a kernel.

For a centered observable on the output one may delete
the last two terms in the exponent and retain the first
term for the actual equation contact. One may also use
(1) for a specified subset of the equations and
subtract the entire output contact of each remaining
equation on the same history. The equation-to-elementary
mixed form is unchanged in all these prescriptions.
When restoring the first term we always let it act on
the **whole** output polynomial before selecting slots.
A bound obtained by discarding individual summands in
its alternating expansion against $T$ is not used.

## 2. The norm of the difference

Use $d|\rho_t|=\|T\|d\mu/\mathcal Z$ with
$T=\Phi(v_t^{\rm hist};\zeta)$.
For a set $I$ of $b$ elementary tags, including the
empty set, write $[\,\cdot\,]_I$ for its coefficient
with all output slots retained, in the order above.
For the unit profiles at each fixed $b$ we have
$$
 \boxed{\displaystyle
  \frac1{\mathcal Z}\int e^{C' V_t}
      \|[\widetilde{\mathcal Y}-\mathcal Y]_I\|\,d\mu
                  \le C_{b,d,C'} a^{\varepsilon/4}.}               \tag{2}
$$
Here $C'>0$ is arbitrary fixed. This also holds for
the choices of §1. All norms inside the integral
are Hilbert norms on the output coefficients.

To prove it write $\mathcal Y=Z_{\rm c}T+E$,
with $Z_{\rm c}$ the **actual** mixed and noise
exponential of joint (2). Before any replacements
of the profile scalar products, contacts §3
after [hybrid (3)](overlap_spectrum_hybrid_dec25.md)
gives, for each subset $A\subseteq I$,
$$
        \frac1{\mathcal Z}\int e^{C' V_t}
                    \|[E]_A\|\,d\mu\le C_{b,d,C'}a^{\varepsilon/2}.
                                                                    \tag{3}
$$
For clarity, each nonempty ordinary centered list
has at least the factor $a^\varepsilon$ there.
A fine elementary contact not in $Z_{\rm c}$ has
a factor $a$. At fixed degree the other elementary
pairings grow at worst polynomially in $1+y$
by the pointwise counting bounds of equation §1
and the direct sum for births in joint (4).
The fixed volume factors are at most a power of
$1+y$ by [moments §1](overlap_spectrum_moments_dec25.md).
This gives (3) also directly at fixed degree,
without using a growing source radius.

Exterior multiplication by a row has norm at most
its Euclidean norm, by a unitary rotation of the
slot space. For each $\delta>0$ the first two
row types of (1) cost respectively
$C_{\delta,d}a^{-\delta}$ and
$C_{\delta,d}a^{1-\delta}$ by equation (2).
For the output two-form the sum of the absolute
entries is bounded by
$(12V_t)^2\|B_t\|^2$, hence at most
$C_{\delta,d}a^{1-\delta}$, by the same proof.
Its exponential less one has this bound in
operator norm as well. These estimates apply
after interleaving the source variables with the
output variables, since moving a source through
a homogeneous component only changes its sign.
At most $b$ rows occur. For example the number
of choices from the two mixed terms is bounded
by $2^b b!$ before using the exponential divisors.

Choose $\delta=\varepsilon/[16(b+2)]$. Terms
in the difference using $E$ cost at most a fixed
constant times $a^{\varepsilon/2-b\delta}$ by (3).
On $Z_{\rm c}T$ all terms with at least one new
ordinary or output pair cost at most
$C_{b,d,C'}a^{1-(b+2)\delta}$ after allowing
$a^{-\delta}$ for the fixed polynomial and
volume factors. In the remaining terms at least
one equation row is present. Anticommute one such
row to $T$ and apply local (4) or paths (2).
The other rows cost at most
$C_{b,d}a^{-(b-1)\delta}$, so these terms cost at
most $C_{b,d,C'}a^{4/5-b\delta}$. This proves (2).
The use of the first contact on $T$ is essential
even on a fixed torus.

## 3. Selecting the physical word

At any $s<t$ the same simultaneous substitution
on the output polynomial yields the row $B_s$
by $B_{s,t}B_t=B_s$. The contraction matrix in
(1) transforms on both of its ends. Consequently
(1)–(2) also apply when taking separately chosen
output rows at any fixed finite list of such
resolutions, with a common history. Indeed each
additional row is a linear functional on $B_t$
of bounded norm by [variation §3](overlap_division_variation_dec24.md).
A coefficient of the selected slots is the
corresponding alternating evaluation of the output
polynomial, of norm at most the product of those
row norms. This statement allows rows chosen from
bounded data on the history. Homogeneity restores
the data bounds, the cell conversions and the
elementary test norms. The norm bound on the
evaluation holds also after adjoining an operator
of cost $e^{C' V_t}$ **in total** by using (2)
with the enlarged constant.

For example one can retain the current insertions
of [birth §1](overlap_division_birth_dec25.md)
in their prescribed centered scheme. In this case
their incident subtractions as a group are those
of combined (4). For the fully raw test of (1)
one may instead apply the same ordered extraction
to the output with all indicated pairs restored.
The resulting changes tend to zero by (2)
and birth (2), with the degree-two and scalar
subtractions still present. To see the ordering
directly, in $\Phi$ a word of $X$ letters selects
the indicated slots including their permutation
relative to the unmeasured ones. Its measured
coefficient is therefore multilinear in the same
raw argument slots when applied to (1).
Equation (2) compares these **whole** prescriptions.
It gives no estimate for a single chosen pairing
of an equation with one prescribed slot inside
an otherwise uncontracted word.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
