# Wilson clover products at arbitrary order, including coincident scalar contacts

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270).
Wilson–Majorana C14, C18, D01–D04 and D10.
Li Botao, operator. OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
Use the [target](wilson_clover_target_dec23.md) through
**4f3ffe50065ac83a83ae93d07022942d7fdc9b84** but now the
**whole** mass cap $|m|\le1/2592$. In §§1–3 take any $N$
with $\beta/\log N$ in a fixed compact positive interval.
Keep the original signed thermal normalization.
There is no hypothesis on the sign of the individual Pfaffians.

The [fixed-order calculation §3](wilson_clover_distributions_dec20.md),
blob **12728e09c09e2208b1c045281c94b691cae2ea5e**,
permits a constant depending on every insertion count.
The [uniform current estimate](wilson_local_sheets_dec20.md),
blob **67b8f29e152ae1f1628d682f2fe934512336972c**,
uses at most twelve fixed gluinos per center to control
the charged sectors. After equation pairings one can instead
have arbitrarily many **bosonic** temporal plaquettes at
one bond, all at the same time. We keep these multiplicities.

## 1. An electric cutoff estimate with no incidence condition

Use $G_R=B^{1/2}K^{1/2}$ on singlets with static factors $R$
as in [static electric (1)](wilson_static_electric_dec20.md),
blob **e080d072a2c3aa079791cfacca64f0b786e923e4**,
and $\tau=Z_1^{1/N}$. Allow $p'$ factors, each an adjacent
fundamental pair or a single adjoint at a site. There is
no bound on $p'$. For doubled electric spins $j_e$ put
$$
 L_e=\max\{1,(j_e+1)/(A\beta)\},\qquad
 L=\prod_{e\ {\rm spatial\ bonds}}L_e .
$$
For any fixed $s>0$ there is a fixed $A$ sufficiently large
such that
$$
               \boxed{\|G_R L^s\|_{2N}\le C^{1+p'}\sqrt\tau .}      \tag{1}
$$
Subscripts on operator norms are Schatten exponents.
Indeed, for an irreducible list $l$ occurring in $R$,
the total doubled spin is at most $2p'$. The sites of
odd spin residue can be paired along paths of total
length at most $p'$ by retaining the fundamental bonds
modulo two and removing cycles. The total multiplicity
of all lists is at most $4^{p'}$. Apply static electric (1),
including its $N$th-root direct sum, with exponent $a_0>0$
there and $d(j)=j\log(1+j/\beta)$. For any set $E$ of bonds,
$$
 \left\|G_R\exp\!\left(a_0\sum_{e\in E\ {\rm bonds}}d(j_e)\right)
                                                     \right\|_{2N}
    \le \sqrt\tau\exp\!\left(Cp'+C|E|(1+\beta\epsilon_N^2)\right),
                      \qquad \epsilon_N\longrightarrow0 .
$$
Split according to the exact set $E$ with $L_e>1$.
On this event $s\log L_e\le a_0 d(j_e)/2$ for each
$e\in E$ at large $\beta$, and $d(j_e)\ge c A\beta$.
Multiply on the right by the corresponding diagonal
contraction, keeping the remaining saving
$\exp(-c' A\beta |E|)$. Sum over sets. After the
$o(\beta)$ loss per selected bond the extra factor is
at most $(1+e^{-c'A\beta/2})^{3N^3}\le C$ on choosing $A$.
This proves (1). The empty list on an untouched half-step
will use the exact norm $\sqrt\tau$ without the constant.

## 2. A bound with arbitrary scalar powers

Take $p$ ordered clover–gluinos $Y\cdot\lambda$ with the
individual plane and spin readouts of local sheets §1 and
spatial counting profiles of norm at most one. Also take $q$
spatial sums, each with absolute weight sum at most one,
of translates of
$$
          \frac{F_{\mu\nu}(u)}g\cdot
          \operatorname{Ad}(U_{u\leftarrow v})
                                      \frac{F_{\rho\sigma}(v)}g .
$$
Here $U_{u\leftarrow v}$ is any fixed path of length at
most a fixed integer and $u,v$ are in a fixed bounded
neighborhood of the scalar center, as in
[raw intervals (1)](wilson_raw_interval_dec22.md),
blob **34f7f7dd1bbd39ac97fb24fa9deba959d092bd78**.
This includes the common site and empty path. All centers
have prescribed times. With all phases and order signs
included, for $p+q>0$,
$$
 \boxed{\displaystyle
    |\langle\text{ordered product}\rangle|
       \le C^{p+q}\,\beta^{p/2+q}\sqrt{p!}.}                        \tag{2}
$$
The same bound applies before closing a neutral interval
of $s'$ consecutive slices containing all the marks and
both ends of each marked transition. Divide its transfer
by $\tau^{s'}$ and take norm $N/s'$. The constant depends
only on the fixed parameter, path and readout bounds.

Fix the $q$ scalar positions first. Expand their leaves
and paths with absolute coefficient cost $(C\beta)^q$.
This uses bounded products of spatial matrices and at
most $Cq$ total static factors on transitions. Each
temporal leaf gives two fundamentals at the ends of
a spatial bond, and each temporal path entry an adjoint.
No angular differentiation has yet been used. Retain
all the external indices of the endpoint matrices.

Apply [ordered contacts (1)–(4)](wilson_spread_contacts_dec19.md),
blob **c9731e6b114babd0a7968b0387d9e152d688444f**,
to the $p$ clover–gluinos only. In (1) there the
derivatives act just on the original kinetic kernel.
When moved past the center multiplications these
derivatives can hit the extra scalar endpoints too.
For example a final derivative gives $-a K D b$ in the
notation there, including the hit on $b$. Each extra
hit costs at most $C/\sqrt\beta$ on a single matrix,
in addition to the bracket coefficient if applicable.
Repeated hits insert ordered generators in the same
finite representation. A pass term always keeps the
unrestricted sum over its label.

Declare the nonsingleton current labels of contacts §3
fixed as there, also declaring fixed each label involved
in a hit on an extra endpoint. All fixed gluinos are
still in their center's coherent integral. Thus there
are at most twelve such labels per spacetime center
in a nonzero term. Unspent simple derivatives use one
canonical type on each outside list. Every other
independent label is a magnetic or force row of size
$C\sqrt\beta$, or an odd block of three rows with bounded
coefficient. Contacts (3) applies to the full joint
multiplication, with $\sqrt{H_i}\le C\sqrt\beta$.
Extra scalar endpoint matrices and their hits cost
$C^{p+q}$ after the scales above have been extracted.

Here is a direct angular bound using only $\|f\|_2\le1$.
We use the polynomial argument of [weighted rows §2](wilson_spread_rows_dec19.md),
blob **bb7eb2ec7c4a600778b28f5df782417705d75361**.
Neither its hypothesis $\|f\|_\infty\le1/N$ nor any moment
of its $Q_i$ is used. Work on a joint electric tuple.
In a whole half-list multiply every angular factor on
bond $e$ by $z_e/L_e$ for complex $|z_e|\le1$.
Each scaled generator now has norm at most
$j_e/(2\sqrt\beta L_e)\le A\sqrt\beta/2$. Write $X_x$
for the resulting fixed finite sum of such generators
times matching canonical annihilators or creators at $x$.
At distinct centers $\{X_x,X_y^\dagger\}=0$ since the
canonical rows anticommute and even the two end actions
of a shared bond commute. Thus for $X=\sum_{x\ {\rm sites}}
f(x)X_x$,
$$
 \|X\|^2\le \|\{X,X^\dagger\}\|
       \le 2\sum_{x\ {\rm sites}}|f(x)|^2\|X_x\|^2\le C_A\beta .
$$
An exposed bracket $D/\beta$ with this division costs
$C_A$ including its output components. Take the product
of these bounds. For each $e$ the operator polynomial
has degree at most $12+24=36$ in $z_e$. Indeed the
canonical list has just one type, with six modes at
each end, and the exposed brackets each use a fixed
original label at one end, at most twelve there. These
counts involve the **current** labels alone. Pair with
two unit vectors and use the disk maximum principle
on the reversed polynomial in each variable successively.
Substitution $z_e=L_e$ therefore costs at most $L^{36}$
per half. The operator divided by this positive weight
and the product of the displayed constants is a contraction
on the direct sum, since the angular list preserves every
electric tuple. The $q$ scalar
marks supplied no derivatives. Use (1) with $s=36$ on
the full resulting sector. All exposed adjoints and
temporal pairs, including the additional scalar factors,
total at most $C(p+q)$ over all marked halves. Unrestricted
incidence in (1) is essential here. The estimate uses
the actual combined intertwiners on the two sides of
every Gauss projection. The bounds of the expanded
finite tensors can be taken before projection.

## 3. The number of hits and the remaining sums

For fixed positions of the fixed current labels and
the scalars the count in contacts §4 is $C^{p+q}$,
even with repeated hits on scalar endpoints. In detail
all choices internal to the current list still have
the bounded local counts there, by the twelve-label test.
At a center $z$ let $n_z$ count the extra scalar matrix
occurrences on bonds incident to that center's possible
derivatives. Then
$\sum_{z\ {\rm spacetime\ centers}}n_z\le Cq$.
The additional choices, including repeated choices
of an already hit occurrence, are bounded by
$$
 \prod_{z\ {\rm spacetime\ centers}}(1+n_z)^{12}
        \le \exp(12 Cq).
$$
Indeed each such choice spends at least one fixed
derivative label at that center. Brackets use the same
endpoint action throughout. The Leibniz rule differentiates
one link matrix by inserting a generator, without creating
a second differentiable occurrence of that matrix.

A fixed label either has a fixed **current** neighbor
within the spacetime distances of contacts §3 or lies
within bounded distance of a scalar occurrence. Split
off the $h$ labels with no such current neighbor. Each
has at most $Cq$ possible positions, costing
$C\sqrt q$ by Cauchy–Schwarz on its full profile. The
remaining fixed list still has a neighbor at every
vertex. By contacts (4) its product of absolute spatial
weights sums to at most $C^p\sqrt{(p-h)!}$. We can
drop separation restrictions between these two lists
in this upper bound. Choices of their membership cost
at most $3^p$. Since $q^h\le e^q h!$,
$$
           q^{h/2}\sqrt{(p-h)!}\le e^{q/2}\sqrt{p!}.
$$
Use one at $h=0$. All independent profiles were kept
inside their angular or coherent sums. Summing the
original scalar weights now costs one per scalar.
Schatten Hölder with exponent $2N$ on all halves gives
(2), since the number of halves with extra constants
is at most $C(p+q)$ and the untouched halves are exact.
Keeping the outside ends open gives precisely the
claimed interval exponent. This calculation does not
replace the signed measure by its absolute value.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
