# Positive-time representatives and the reflected overlap limit

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap D04, D06–D08, D10 and D12.
Li Botao, operator. OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
Use the [test family](overlap_radial_target_dec23.md)
and [limits (1)–(4)](overlap_radial_limits_dec23.md)
through **7e03d7e073419151c2a84826c47e32936b94c4af**,
including the mass window $a\beta^{-1/10}\le m\le1$.

## 1. The two half products

Take finitely many ordered words $F_i$ in that family,
including the identity, either parity, and different profiles
and graphs for each word. The points, graphs and anchors
belong to one compact region in $t\ge\tau>0$ in the chosen
lift. Require the same positive margin to the opposite
reflection plane on a finite torus. Use the equation
correction inside each word. Ordinary rows remain unmodified.
We use the [original reflection (9)–(16)](sources20_temporal_forms.md),
blob **b556461134bc79ebd40b319440b0d72159e09b34**.
With $r_\theta$ the signed site reflection and
$S=C\gamma_4r_\theta$ the real spin and site matrix,
$$
 \Theta(FG)=(\Theta G)(\Theta F),\qquad
 \overline{D_m(U^\theta)}S=S D_m(U),\qquad
 S C^{-1}S^T=-C^{-1}.
$$
Indeed [force reflection (1)](force_words_reflection.md),
blob **3f485e454f5fab097a436b6f4bd29f7f2ee6deb0**,
is linear in $D$, and the scalar mass has the same identity.
Time reversal carries all the connectors and subdivisions
on that half together. Complex conjugation acts on the
reading of the reflected oriented graph. A field-order pair
of equations has contraction $-D_m C^{-1}$ before its two
profiles and factors of $a^{-1/2}$. The reversal of this skew
matrix cancels the minus in the charge transformation.
Thus the reflected correction is the correction of the reversed
word, by expanding over disjoint pairs. The mixed contraction
$-C^{-1}$ transforms the same way.

The product of the separately corrected words differs from
the joint prescription by the **cross** equation contraction.
Finite support of the tag profiles alone cannot remove it.
We bound this term and also replace the insertions by actual
positive-time representatives.

## 2. A local representative with the original action

Let $k=\lfloor\tau/(8a)\rfloor$, and let $D_{m,k}$ use just the
first $k$ terms of [the sign series (4)](overlap_spatial_filter_dec22.md),
blob **fab514213ca0ba8c9ecff284d84b747e0d55108b**,
in $D_m$. Each factor $H$ takes at most one hop and every
coefficient is at most one in absolute value before the
factor $H/8$. The gap and upper bound there give
$$
 \|D_{m,k}-D_m\|\le 64(127/128)^k,\qquad
 \text{maximum path length}\le 2k-1.                               \tag{1}
$$
The polynomial is odd in $H$ in place of the sign, so
(13)–(15) in the reflection source apply termwise. Also
$\Gamma H(1-H^2/64)^r$ is the negative-mass Wilson operator
times a real polynomial of its squared modulus. Its charge
transpose is itself after conjugation by $C$, by
$D_W^TC=CD_W$ and
$(D_W D_W^\dagger)^r D_W=D_W(D_W^\dagger D_W)^r$.
Consequently $D_{m,k} C^{-1}$ is skew.

In the equation rows of $F_i$ and their internal corrections
only, substitute $D_{m,k}$ for $D_m$. Call the resulting
polynomial $F_{i,k}$. In particular with $V$ stacking the
equation covectors $v^T$ and $\xi$ their odd tags, the factor
inserted on this side before any integration is exactly
$$
 \exp\left(a^{-1/2}\xi^T V D_{m,k}\lambda
      -\tfrac1{2a}\xi^T V D_{m,k} C^{-1} V^T\xi\right).
$$
There is no inverse in this polynomial. All its paths lie
in positive time for small $a$, by (1) and the vanishing
physical discretization error. It is gauge covariant with the very same ends.
Both the action and the denominator still contain $D_m$.
Use the same substitution in a reflected word by the
termwise identity. The cross block of $D_{m,k} C^{-1}$ on
the two supports vanishes by range, and the corresponding
untruncated entry with the two profiles is bounded by
$C a^{-1}(127/128)^k$.

Only **after integrating the fermions** at fixed links does
the source-order matrix with two truncated equations and
their internal subtraction acquire the kernel
$$
 a^{-1}\big[D_{m,k}D_m^{-1}D_{m,k}-D_{m,k}\big]C^{-1}
       =a^{-1}D_{m,k}D_m^{-1}(D_{m,k}-D_m)C^{-1}.
$$
The right equation in the contraction uses its charge transpose.
For a cross pair one obtains the same entry between the two
supports since the subtraction there vanishes. A mixed
pair changes by the kernel
$(D_{m,k}-D_m)D_m^{-1}C^{-1}$. This includes cross pairs.
An ordinary pair is unchanged. Thus the cost in the norm
of the quadratic exponent compared to the full **joint**
prescription at total tag radius $R$ is at most
$$
             C R^2 (a m)^{-1}(127/128)^k.
$$
This also bounds the error with untruncated insertions and
two separate corrections, by the preceding cross estimate.
The joint exponent itself costs at most $C R^2(1+a/m)$.
Using the exponential series as in [spectrum §2](overlap_radial_spectrum_dec23.md)
gives a uniform error for either prescription bounded by
$$
  \frac{C_R}{a m}(127/128)^k
                \exp\{C_R(1+a/m)\}
                   \le C_{R,\tau} e^{-c\tau/a}.                     \tag{2}
$$
Indeed $\log(1/a)=O(\beta)$ and $a/m\le\beta^{1/10}$.
These estimates hold before gauge averaging for all unit
test balls. They pass to smooth joint profiles by the
absolutely summed expansion in limits §3, and to bounded
graph spectators by multiplication. The physical condition
on the inverse is essential. Exponential decay of the
equation kernel by itself does not imply (2) at $m=0$.

## 3. Rank and quotient

Let $s(F)$ be the field-order value in limits (4) integrated
against the graph function and extended linearly. At the
three limit orders of limits §3,
$$
 \boxed{\displaystyle
    \lim\langle(\Theta F_{i,k})F_{j,k}\rangle_m
      =\lim\langle(\Theta F_i)F_j\rangle_m
      =\overline{s(F_i)}s(F_j).}                                    \tag{3}
$$
For the volume-first order at each fixed cutoff, $k$ is fixed
and the local convergence and inverse approximation in
[box state §3](overlap_thermal_boxes_state_dec23.md) apply.
For all orders, (2) reduces to the same joint distribution.
Use limits on the union of both graphs, retaining the actual
reflected rounding. The two halves are disjoint in time.
The isolated runs from one side remain unused by the other.
The estimates on the two time orders in spectrum §1 allow
this reflected rule. Mixed pairings between the halves have
disjoint position supports. Within the negative half their
charge sign cancels the order reversal. The surviving direct
sum Pfaffian therefore factors, and vanishes for odd size on
either side. Distinct graph segments in the two halves are
independent under the limiting product Haar law. This proves
(3). Independent smooth averages of the rigid placements
with the common margin are also allowed by the domination
in limits §4 and (2).

For a fixed family the error on the quadratic form of
coefficients $c_i$ is bounded in modulus by
$$
 C\left[\beta^{-1/50}
   +(\eta+\beta^{-1/16}\ell^{20})^{1/2}
   +q^{3/2}\beta^{-1/16}\ell^{20}
   + e^{-c\tau/a}\right]
      \left(\sum_{i\ {\rm words}}|c_i|\right)^2 ,
$$
where $q$ counts the elementary segments of the common fixed
graph including the reflected side. This gives a lower bound
by the negative of the error, without finite-cutoff reflection
positivity. The [finite null-direction counterexample](reflected_null_direction.md)
uses a growing top exterior product outside this assertion.

The limiting form is positive semidefinite. It has rank one
since $s(1)=1$. Its zero space is precisely the kernel of $s$.
Thus $[F]\mapsto s(F)$ identifies its Hilbert completion with
$\mathbb C$. Positive-time translations act as the identity
by translation invariance of $s$, with generator zero. The
only vector orthogonal to the vacuum is zero. This cannot
establish a mass gap above a nonzero excited sector. Nor does
multiplication at a coincident Euclidean support generally
descend to the quotient. The trace of one simple fundamental
polygon has Haar mean zero and second moment one.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
