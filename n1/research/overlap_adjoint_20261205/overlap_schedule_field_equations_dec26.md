# The field equations of all local fields on the common schedule

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E10.2 and D03.2.2.
Li Botao, operator. Claude Opus 5.6 (Anthropic), 26 December 2026 UTC.
Input main **b62ef8e5cb30162575d963b79cdc50c22c298c0d**. Use

* [Common §1](overlap_schedule_common_dec26.md), blob **c07cdcd69795530093b3566ba10ce8640ca61923**,
* [Integration §§1–3](overlap_schedule_step_dec26.md), blob **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**,
* [Columns §§1–4](overlap_schedule_columns_dec26.md), blob **0af3494e8e99bbc22130965f8848da43fbe0af50**,
* [Products §§1–5](overlap_schedule_products_dec26.md), blob **6e9b4c707fe61b3e652d119cd70eb058fc749b41**,
* [Reflection §5](overlap_schedule_reflection_dec26.md), blob **beb174559c379ad9e4ffc9b8e89671e49aeee1ba**,
* [Translations (5)–(7)](overlap_schedule_translations_dec26.md), blob **5f988c639db34254db83b538ce41e709b3d2a66e**,
* [Limits §§1–4](overlap_schedule_limits_dec26.md), blob **6cb1cb6755310124994ad9b99596bf95b2c66336**,
* [Derivatives (2)](overlap_schedule_derivatives_dec26.md), blob **fbdcb76d2c635202ced943ba9b9ca62f88abf29e**,
* [Fields §1](overlap_fields_all_dimensions_dec25.md), blob **62a24320746e84e9a011578754baed6f9886bbbd**,
* [Both deletions (1)–(5)](overlap_composite_contacts_dec25.md), blob **02e29204efe6f5ff3735143eb36d3046fb870056**,
* [Words (1)–(3)](overlap_occupied_words_dec24.md), blob **72170af7001bbbb355ebe1409d7f09eb4df5b1f1**,
* [Separated equations](overlap_physical_current_deletions_dec26.md), blob **edab90a8a9682744de1942fb76ac6a3278f9a0cc**,
* [Conservation §4](overlap_physical_current_breaking_dec26.md), blob **477bdb1d3696b666bd5bb1da8248c4c04b4c15c4**,
* [Joint limit (1)](overlap_joint_schedule_limits_dec26.md), blob **61cffc261002b5877ff8a6035100c614e8fbff8b**,
* [Joint volume (2)–(3)](overlap_joint_schedule_volume_dec26.md), blob **48faa6d0fc2eb97759fbc6e3de2f1ade5411e5a2**,
* [the supercurrent note §4](overlap_supercurrent_separated_dec25.md), blob **c7243f773b7215c5e43a3654569860108ad099b8**,
* [Collar (4)](overlap_complete_breaking_dec26.md), blob **5a929d45142dc5b2042a37236fb186f63c0bc7cb**,
* [Schedule breaking](overlap_schedule_breaking_dec26.md), blob **0992360b2935d173f30409d694a615f25f76e188**, and
* [Schedule short distance](overlap_schedule_short_distance_dec26.md), blob **405ee400d23b32b4ea4bdf69bd671c8a1e94a5e2**,
  with [its review supplement](overlap_schedule_short_distance_review_supplement_dec26.md) by OpenAI Dot, blob
  **2cacbd56e0331d7dec68ac81910a10ad801b6b72**.

The renormalized local fields of the common schedule are indexed by classical polynomials, without
the use of a field equation. Some of them must be trivial in the limit. In the classical theory these
are the polynomials that contain a field equation, and the identities between a derivative of a field and a derivative
on its profile. Here we show that the same happens in $\omega_\infty$, for all dimensions. *Trivial* means that the
field is a number times the identity. The packets subtract the scalar part of an even field at each step. This is not
the same as its mean value in $\omega_\infty$, so this number need not be zero. For odd fields it is zero.

* **The null fields are the field equations.** Up to each dimension the fields that are multiples of the
  identity at separated points are the limits of the lattice equations of the gluino and of the gauge field,
  multiplied by any local polynomial with open color, and of summation by parts. Their number is
  that of the free theory (Theorem 1). So up to each dimension there are as many independent
  renormalized fields as independent free fields. In particular a total derivative is not a new
  field, up to a multiple of the identity (Corollary 1).
* **Their contacts.** Beside products of local fields of any dimensions, with all coincidences, a
  renormalized field equation is equal to an explicit variation of the product at the cutoff, plus the subtractions of
  this variation, plus its own mean value times the product (Theorem 2). There are no other contacts. The error is at
  most a power of the lattice spacing.

The result is conditional on the packets cited and on their November inputs. Spin is antiperiodic
on all four axes, the center background is trivial, and all topological sectors are summed. $m=0$.
The limits are those of Limits §1, on a further subsequence. No grade is changed here.

## 1. The null fields of the free theory

**Coordinates.** As in Schedule short distance §1 fix a parity and a dimension $\bar w\ge4$ in it,
and let $\mathcal V=\bigoplus_{w+|\gamma|\le\bar w}V_w$ with the elements $V=(v_{w,\gamma})$.
$V_w$ is the space (2) of Fields. $V$ stands for the sum of the fields $v_{w,\gamma}$ on the
profiles $\partial^\gamma f$. As there each vector of $V_w$ has its own field, also a total
derivative, and $\omega_\infty$ is the functional for all these labels. Call $w+|\gamma|$ the
*total weight*, and the number $m=n+k$ of curvatures and gluinos the *degree* of a component. For
the free fields let $\Phi(V;f)=\sum\Phi(v_{w,\gamma};\partial^\gamma f)$ as there.
$\mathcal N^0\subset\mathcal V$ is the space of all $V$ for which $\Phi(V;f)$ is a multiple of the
identity beside all products of fields $\Phi(v_i;f_i)$ whose supports are at positive distances
from each other and from $\operatorname{supp}f$.

The mean value of $\Phi(V;f)$ is zero. So for $V\in\mathcal N^0$ it vanishes beside these
products. Let $\partial_\mu v$ be the derivative of a polynomial $v$ in the free theory. There are
three kinds of elements of $\mathcal N^0$, for each multi-index $\gamma$ on the profile with total
weight at most $\bar w$:
$$
 \begin{aligned}
   &(S)&&\partial_\mu v\ \text{ on }\partial^\gamma f\ \ +\ \ v\ \text{ on }\partial_\mu\partial^\gamma f ,\\
   &(E_1)&&P^a\cdot\partial^\alpha(\gamma_\mu\partial_\mu X^a)_\beta\ \text{ on }\partial^\gamma f,\qquad\qquad
     (E_2)\quad P^a\cdot\partial^\alpha\partial_\mu F^a_{\mu\nu}\ \text{ on }\partial^\gamma f .
 \end{aligned}                                                                                            \tag{1}
$$
Here $P^a$ is any polynomial in the jets of $F$ and $X$ with one open color index, covariant under
rotations of the color. It is enough to take $v$ and $P^a$ homogeneous in the weight and in the
number of factors.

**Lemma 1.** *The elements (1) span $\mathcal N^0$.*

*Proof.* Put $Dv=\sum_{w,\gamma}(-\partial)^\gamma v_{w,\gamma}$, a sum of polynomials of the
weights $w'\le\bar w$. Then $\Phi(V;f)=\sum_{w'}\Phi((DV)_{w'};f)$. Modulo (S) each $V$ is equal
to $DV$ on the profile $f$. So let $V=v$ be a polynomial on the profile $f$. Wick polynomials of
different degrees are orthogonal, and the weights can be separated by scaling $f$. So let $v$ be
of one weight and one degree $m$.

Let $\Phi(v;f)$ vanish beside all separated $\Phi(v';f')$. Take the reflection of $\Phi(v;f)$ for
$f$ with support at positive times. Then $\Phi(v;f)$ creates the zero vector from the vacuum. Its
component with $m$ particles is $\int f(x)\,v(u_1,\dots,u_m)(x)\,\mathrm dx$, where each $u_i$ is
a plane wave with a null momentum $p_i$ and a polarization. This is zero for all $f$, so
$v(u_1,\dots,u_m)=0$ at the point $0$ for all $p_i$ and polarizations. Replace $p_i$ by
$\lambda_ip_i$ with independent $\lambda_i>0$. The coefficient of each monomial in the $\lambda_i$
is a part of $v$ that depends on the homogeneous jets of the $u_i$ of fixed degrees $r_i$, $l_i$,
and it vanishes too. The homogeneous polynomial solutions of degree $r$ of the free equations of
$F$ form two irreducible representations of $\mathrm{Spin}(4)$, one for each duality, with the
spins $(\frac r2+1,\frac r2)$ and $(\frac r2,\frac r2+1)$. For the gluino they have the spins
$(\frac{l+1}2,\frac l2)$ and $(\frac l2,\frac{l+1}2)$. The terms $(p\cdot x)^r$ times the
polarization in the plane waves are nonzero elements, and the span of those with
$p=(\vec p,\mathrm i|\vec p|)$ is invariant under the complex rotations, because the null vectors
of this form are Zariski dense in the null cone. So they span these representations. So $v$
vanishes on all lists of jets that solve the free equations.

A polynomial on a vector space that vanishes on a linear subspace is in the ideal of the linear
forms that vanish on this subspace. Here the space is that of the jets with $\mathrm dF=0$, and
the subspace is that of the solutions. In each degree the linear forms are spanned by the
coefficients of $\partial^\alpha(\gamma\cdot\partial X)$ and
$\partial^\alpha\partial_\mu F_{\mu\nu}$ at $0$, since a homogeneous polynomial solves the
equation if and only if these vanish. So $v=\sum_iE_i^aQ_i^a$ with polynomials $Q^a_i$. Average
over the rotations of the color. The average of $E_i^aQ_i^a$ is $E_i^aP_i^a$ with a covariant
$P_i^a$. $\square$

So $\dim\mathcal V/\mathcal N^0$ is the number of invariant polynomials of weight at most $\bar w$
in the jets of solutions, $2(r+1)(r+3)$ for $F$ in degree $r$ and $2(l+1)(l+2)$ for $X$ in degree
$l$ for each color. Table 1 is computed with the Haar integral over the color.

| $w$ | $3$ | $\frac72$ | $4$ | $\frac92$ | $5$ | $\frac{11}2$ | $6$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| $\dim V_w$ | 6 | 24 | 85 | 196 | 460 | 960 | 2065 |
| independent free fields | 6 | 24 | 69 | 156 | 318 | 636 | 1253 |
| equations | 0 | 0 | 16 | 40 | 142 | 324 | 812 |

## 2. The lattice equations

We work at the level $N$ of the original lattice. $X$ are the centered letters, $D$ is the overlap
operator, and $\mathcal X$ denotes link derivatives.

**Order of the letters.** Words and rows are ordered polynomials in the centered letters $X$ as
operators, as in Both deletions, and $\omega_{d,N}$ of such a polynomial is the matrix element of
Words §1 with the gauge integral. A row has parts with different numbers of letters, because a
deletion removes two. If one writes them as monomials of the physical field in field order, the
part with $k$ letters gets the sign $\mathrm i^{k-(k\bmod2)}$, by (3) of Words and §5 of
Reflection, up to a common phase of the row. So in field order a term with one deletion has the
opposite sign relative to its equation, since $\mathrm i^2=-1$. The columns, the readings and the
fields $O_N(V;f)$ use the coordinates $X$ too, by (13) of Reflection. The change to field order is
a diagonal matrix of signs on the types of fields. It is the same at all levels, commutes with
derivatives of the profile, and maps $\mathcal N^0$ to itself. Indeed the elements (1) can be taken
homogeneous in the number of letters, since each monomial in $P$ can be taken alone, and these
span $\mathcal N^0$. So all statements below hold in both orders if the vectors are converted.

**The gluino equation.** Let $\mathsf P(o)$ be a stencil with one open color index at $o$: a
product of $n$ transported centered differences of clovers and $k-1$ such differences of letters,
contracted to the adjoint representation. Let $\partial^\alpha(DX)$ be the transported centered
difference of $DX$ at $o$. By (1) of Both deletions, for each word $W$ in the letters,
$$
   \omega_{d,N}\big((DX)_i\,\mathsf P\,W\big)=\sum_j\omega_{d,N}\big([(1-D)C^{-1}]_{ij}\,\partial_j(\mathsf P\,W)\big) .
$$
Take the terms with $\partial_j\mathsf P$ to the left. So put
$$
   \mathcal R_1(o)=h^{-k}t_N^{-n}\,2\Big[(\partial^\alpha DX)^a_\beta\,\mathsf P^a-\sum_{j\in\mathsf P}[\,\partial^\alpha(1-D)C^{-1}]^a_{\beta j}\,\partial_j\mathsf P^a\Big] .                                   \tag{2}
$$

**The gauge equation.** Let $\mathsf P(o)$ have $n-1$ clovers and $k$ letters. Let $E_\nu$ be the
gauge force and $\mathcal X=\mathcal X^a_\nu$ the link derivative as in (4) of Both deletions. The
proof there gives for each word $Y^a$ in the letters $X$, differentiable in the links, with the
sum over the color $a$ of the derivative,
$$
 \begin{aligned}
  &\omega_{d,N}\Big(\Big[E^a_\nu+\tfrac{g^2}2\big(-\tfrac12X^TC\dot DX+\tfrac12\operatorname{Tr}\dot D\big)\Big]Y^a\Big)\\
  &\qquad=-\tfrac{g^2}2\,\omega_{d,N}\Big(\dot Y^a-(\dot DX)_l\,\partial_lY^a+\tfrac12B_{lm}\,\partial_l\partial_mY^a\Big),\qquad B=\dot DC^{-1} .
 \end{aligned}                                                                                                \tag{3}
$$
For $Y^a=X_iW$ this is (4) there. The dot is the derivative by $\mathcal X^a_\nu$. It acts on all
coefficients of $Y^a$, also on a transport between the varied link and $o$. Put
$Y^a=\mathsf P^aW$, where $\mathsf P^a$ now includes the transport for the centered difference
$\partial^\alpha$ of the force, and take the terms without a derivative of $W$ to the left. Let
$\mathcal R_2(o)$ be the result, multiplied by $h^{-k}t_N^{-n}$:
$$
   \mathcal R_2(o)=h^{-k}t_N^{-n}\Big\{\Big[E^a_\nu+\tfrac{g^2}2(\cdots)\Big]\mathsf P^a
        +\tfrac{g^2}2\Big(\dot{\mathsf P}^a-(\dot DX)_l\,\partial_l\mathsf P^a+\tfrac12B_{lm}\,\partial_l\partial_m\mathsf P^a\Big)\Big\} .                                       \tag{4}
$$

**Summation by parts.** For $v\in V_w$ and $\mathsf G_v$ as in (5) of Fields let
$$
  \mathcal R_3(f)=\sum_o\Big[f(a_No)\,\tfrac12\big(\mathsf G_v(o+\mu)-\mathsf G_v(o-\mu)\big)+\tfrac12\big(f(a_N(o+\mu))-f(a_N(o-\mu))\big)\,\mathsf G_v(o)\Big]=0 .                    \tag{5}
$$

For $i=1,2$ let $\mathcal R_i(f)=\sum_of(a_No)\mathcal R_i(o)$. In all three cases one can put a
centered difference of $f$ in units of $a_N$ in the place of $f$.

**Lemma 2.** *(a) $\mathcal R_i(f)$ is an admissible raw insertion for Columns and Products, with
one occurrence and a cost of at most $C_{J_N}$.*

*(b) Let $W$ be a product of local fields that start at the level $N$, with all their coincidences
and scalars, and of centered auxiliary observations at finitely many fixed levels, with bounded
jointly Borel coefficients. Let the supports of the fields and all reads of the observations, with
the margins of Reflection §5, have at least the distance $\delta_0>0$ from $\operatorname{supp}f$.
Then*
$$
          |\omega_{d,N}(\mathcal R_i(f)\,W)|\le C_{W,d,f}\,a_N^{-C}\,e^{-c\delta_0/a_N} .                                                   \tag{6}
$$

*(c) Let $\mathfrak n\in\mathcal N^0$ be the element (1) that belongs to $\mathcal R_i$, with
total weight $w_0$ and degree $m_0$, on the profiles in units of $a_N$. The readings of
$\mathcal R_i(f)$ through the total weight $\bar w$, on monomials of the profile in units of
$a_N$, are the coordinates of $\mathfrak n$, plus components of degree $m_0$ and total weight more
than $w_0$, plus components of degree less than $m_0$, both at most $C$, plus an error of size
$Ct_N$. (The readings use short entries only. The tails of the kernels cost $Ce^{-cb_N}$, which is
less than $t_N$.) $C$ does not depend on $N$ and $d$.*

*Proof.* (a) This is Lemma 1 of Schedule breaking. The only change is the finite stencil
$\mathsf P$ at $o$. It adds a fixed number of clovers and letters. Their powers of $t_N^{-1}$ are
paid as there, by the startup gain, and derivatives in the links up to the order $J_N+1$ are as
for the stencils of Fields. The kernels $(1-D)C^{-1}$, $\dot D$ and $B$ have the same expansion in
chains, since $C$ is constant and diagonal in the sites. In (4) the varied link and the letters
$l,m$ of $\mathsf P$ are near $o$. So the chains have the root $o$.

*Correction.* That proof says that the derivative of the collar on a failed test is at most
$C\beta^Ce^{-c\beta}$ relative to the reference. This holds outside a fixed neighborhood of the
identity only. The tests have the size $t_N$. So on a failed test some plaquette has
$2-\operatorname{Tr}U\ge ct_N^2$, and the price is $e^{-c\beta t_N^2}\le e^{-c'S_N^2}$. This is
the startup gain that is used there. By Integration (3), (4) it pays the powers of $\beta$ and of
$t_N^{-1}$. At a zero of the collar one differentiates the weight and not its logarithm. So the
lemma holds as stated.

(b) For $i=3$ the insertion is zero. For $i=1,2$ use the two identities. What is left are the
terms in which at least one of the letters or links that are deleted or varied is in $W$. By the
margins $W$ does not contain the varied links. So at least one letter of $W$ is deleted, with a
kernel that connects it with $o$ or with a varied link near $o$. The kernel is at most
$Ce^{-c\delta_0/a_N}$. This also holds for $\frac12B_{lm}$ with $l$ in $\mathsf P$ and $m$ in $W$.

The rest is the proof of (1) in §§2–4 of Separated equations, which is written for the two rows of
the current. One first integrates over the conditional draws of $W$ that are not read. This uses
the normalization of the conditional laws, before the integration by parts in the links. Then $W$
is a polynomial in microscopic letters, with a number of terms and coefficients at most
$C_{W,d}a_N^{-C}$, whose letters and links are at least at the distance $\delta_0/(2a_N)$ from
$\operatorname{supp}f$, also if its coefficients are only Borel functions. The scalars are
numbers. By (3) there the integral of the absolute value of a microscopic word of fixed length is
at most $C_{W,d}a_N^{-C}$. The rows (2) and (4) differ from the rows there by the stencil
$\mathsf P$, which has a fixed number of letters and clovers, all near $o$. The terms in which a
derivative acts on $\mathsf P$ are in the row.

(c) The readings are taken at links near identity, in the radial gauge, by (3) of Fields.

*Leading part.* In (2) the overlap symbol is $2D(p)=\mathrm i\gamma\cdot p+O(p^2)$. So
$2\partial^\alpha DX$ on polynomial letters is $\partial^\alpha(\gamma_\mu\partial_\mu X)$ plus
derivatives of higher order. The stencil $\mathsf P$ has the reading of the polynomial $P$ plus
readings of higher weight with the same degree, by the proof of Lemma 2 of Fields. In (4)
$E_\nu/t_N$ is $\sum_\mu\partial_\mu F_{\mu\nu}$ to first order plus higher derivatives, up to the
collar. In (5) the difference of the two stencils has the reading $\partial_\mu v$ plus readings
of higher weight, and the centered difference of $f$ is $a_N\partial_\mu f$ plus differences of
higher order.

*The collar.* By (4) of Collar $\log w(U)=\log w(1)-\kappa a+r(a)$ with $a=2-\operatorname{Tr}U$,
$r(0)=r'(0)=0$ and a number $\kappa>0$ that depends on the collar only. So the force of the full
weight is $(1+2\kappa/\beta)E^W_\nu+\frac{g^2}2\mathcal X\sum r(a)$ with the force $E^W_\nu$ of
the Wilson weight. In normalized links $a=O(t_N^2)$ and $\mathcal Xa=O(t_N)$, with the same powers
after further normalized derivatives, up to constants. After division by $t_N$ the last term is at
most $Cg^2t_N^2$. The first correction has the factor $2\kappa/\beta=\kappa g^2/2\le Ct_N^2$. Both
are in the error $Ct_N$. (Lemma 3 of the supercurrent note says that the collar has no second
derivative at identity. This is false, since $\kappa>0$. It was corrected in Collar §1.)

*More factors.* A further factor of the curvature comes with a further factor $t_N$: transports,
commutators, the higher orders of the clover and of the force, and the dependence of $D$ on the
links.

*Contacts.* In (2) a deletion removes the letter of the equation and one letter of $\mathsf P$.
The factor is $h_N^{-2}\le1$, and the kernel at identity is a bounded number. In (4) use
$g^2\le Ct_N^2S_N^{-2}$, since $g^2=4/\beta$ and $t_N=x_N^{-1/2}S_N$ by Integration §1. The number
$h^2$ is less than $S_N$ by (3) there. The term $-\frac12X^TC\dot DX$ has two letters more and one
curvature less, with the factor $g^2h^2/t_N\le Ct_N$. In $\dot{\mathsf P}^a$ a derivative of a
clover replaces this clover by a number and costs $g^2t_N^{-2}\le CS_N^{-2}$, and two factors are
lost. A derivative of a transport costs $g^2t_N^{-1}\le Ct_N$. The trace, the term with $\dot DX$
and the term with $B$ have the factor $g^2t_N^{-1}$ too. $\square$

So the contacts within one row lower the degree by two. This is what a Wick ordering does.

**Lemma 3.** *Let $\mathfrak n_1,\dots,\mathfrak n_\nu$ be a basis of $\mathcal N^0$ of elements
(1), and $c_1,\dots,c_\nu\in\mathcal V$ the coordinates at the level $N$ of the readings of their
rows, $\mathcal P\mathcal D_Nc_i=\mathcal P\mathcal R_i$. There is a $c>0$, independent of $N$ and
$d$, with $|\sum\alpha_ic_i|\ge c\,|\alpha|$ for all $\alpha\in\mathbb C^\nu$ and $N\ge N_0$.*

*Proof.* The elements (1) are homogeneous in the total weight and in the degree. Order the pairs
(degree, total weight) such that a pair is later if its degree is smaller, or if the degree is the
same and the total weight is larger. By Lemma 2 (c) the readings of the row $i$ are
$\mathfrak n_i$ in its own pair, bounded terms in later pairs, and $O(t_N)$. At the level $N$ the
columns are the raw stencils $\mathsf G_v$ of Fields (5) themselves. By Lemma 2 and (14) of Fields
the matrix $\mathcal P\mathcal D_N$ has the same form, with the identity in the place of
$\mathfrak n_i$ and with bounds that do not depend on the level, on $h_N$ and on the period. (The
bounds in Columns §4 depend on $J_N$ and are not used here.) So $c_i=\mathfrak n_i$ plus bounded
terms in later pairs plus $O(t_N)$. The $\mathfrak n_i$ of one pair are linearly independent. Take
the pairs in their order. For each pair the coefficients $\alpha_i$ of its rows are bounded by a
constant times $|\sum\alpha_ic_i|$, the coefficients of the earlier pairs and $t_N|\alpha|$. So
$|\alpha|\le C|\sum\alpha_ic_i|+Ct_N|\alpha|$. $\square$

## 3. Null fields

**Units for one label.** Columns measure a derivative of the profile at the level $s$ in units of
$\rho_s=b_s^2a_s$. For the comparison at the level $N$ this is too coarse, since $b_N$ is much
larger than $L_N$. For one label we use units of $a_s$, as in (3) of Schedule breaking. The array
at the level $s$ is the sum over the bare sites $o'$ of the transports of the row at $o'$, at the
root $o$ that is the ancestor of $o'$, and the profile is read at $o'$. So $|a_No'-a_so|\le Ca_s$,
and the monomials $\ell^{[\alpha]}$ in units of $a_s$ are bounded. A monomial at the parent is
$$
   \big(L^{-1}\ell+\delta/L\big)^{\alpha},\qquad|\delta|\le L ,
$$
at a child. With these units (2)–(8) of Columns hold for one label, with $a_{s+1}/a_s=L^{-1}$ in
the place of $\rho_{s+1}/\rho_s$. In fact the proofs there use $\rho_s$ only for the bound
$b_sa_s\le\rho_s$ on the distance between a root and the arguments of the profiles, which is $a_s$
here. For $\bar w=\frac92$ this is Lemma 2 of Schedule breaking. The coordinates in the two units
differ by the factors $b_s^{2|\gamma|}$, and the fields are the same. At the fixed level $r$ this
is a constant. A bound on an array in units of $a_s$ holds in units of $\rho_s$ too.

**Effective vectors.** Let $r$ be the reference level of $\mathcal V$ and $r\le s\le N$. Let
$\mathcal T_s$ be the linear step with the sum over the children. By Columns (4), (7) and (8)
$$
           \mathcal T_s\,\mathcal D_{s+1}[v]=\mathcal D_s[\mathcal L_{s+1,s}^{-1}v],\qquad \|\mathcal L_{s,i}\|\le C_\epsilon M_{i,s}^{\bar w-4+\epsilon},\qquad
           \|\mathcal L_{s+1,s}\|\le C_jL^{\bar w-4},                                                                                     \tag{7}
$$
$j=J_{s+1}$, $L=L_{s+1}$. For a row $\mathcal R=\mathcal R_i$ put $Q_N=\mathcal R-\mathcal D_N[c]$
and, downwards, $z_s=(\mathcal P\mathcal D_s)^{-1}\mathcal P\mathcal T_sQ_{s+1}$ and
$Q_s=\mathcal T_sQ_{s+1}-\mathcal D_s[z_s]$. By Columns (3) with the $L^4$ children
$$
            |Q_s|+|z_s|\le C_{J_N}\prod_{i=s+1}^N\big(C_{J_i}L_i^{-(\bar w-3)}\big) .                                                              \tag{8}
$$
So the array of $\mathcal R$ at the level $s$ is
$\mathcal D_s[\mathcal L_{N,s}^{-1}\mathsf w-r_s]+Q_s$ with
$$
           \mathsf w=c+\sum_{r\le s<N}\mathcal L_{N,s}z_s,\qquad r_s=\sum_{r\le i<s}\mathcal L_{s,i}z_i .                                                        \tag{9}
$$
The term $s$ in $\mathsf w$ is at most $C_{J_N}\prod_{i=s+1}^N(C_{J_i}^2L_i^{-1})$. As in (11) of
Schedule breaking, with the condition (1) there on $L(j)$ for the constants $C_j$ of all
$\bar w\le j$,
$$
                 |\mathsf w-c|\le L(J_N)^{-9/10}\longrightarrow0 .                                                                                    \tag{10}
$$
By (7), (8) and Integration (3) the array of $\mathcal R-\mathcal D_N[\mathsf w]$ at the level $s$
is at most
$$
         |Q_s|+C_{J_s}|r_s|\le C_\epsilon M_{0,N}^{\epsilon}\,M_{s,N}^{-(\bar w-3)} .                                                                  \tag{11}
$$
These bounds are for $s\ge r$. The steps below $r$ are finitely many. Here $r_s$ is summed with
$M_{i,s}^{\bar w-4+\epsilon}M_{i,N}^{-(\bar w-3)+\epsilon}\le M_{s,N}^{-(\bar w-3)+\epsilon}M_{i,s}^{-1+2\epsilon}$.

**Lattice null vectors.** By (10) and Lemma 3 the vectors $\mathsf w_1,\dots,\mathsf w_\nu$ of the
rows in Lemma 3 are linearly independent for $N\ge N_0$, with the constant $c/2$. Let
$$
      \mathcal N_{d,N}=\mathcal L_{N,r}^{-1}\operatorname{span}\{\mathsf w_1,\dots,\mathsf w_\nu\}\subset\mathcal V,\qquad \dim\mathcal N_{d,N}=\nu=\dim\mathcal N^0 .                       \tag{12}
$$
A single row with a nonzero element (1) can always be put into the basis of Lemma 3.

*Redundant rows.* There are more elements (1) than $\nu$, and so there are combinations of rows
whose classical element is zero. Such a combination can have a small nonzero effective vector. We
say nothing about the direction of this vector, and do not divide by its length. Below only the
rows of one basis are combined. The span of the $\mathsf w_i$ can depend on the basis at a finite
$N$, but not in the limit, by Theorem 1.

**Scalars.** Products are taken with the corrected scalars of Translations (5). The exponent
$D(f)$ there is a polynomial in the sources of the labels with numbers as coefficients. Let
$\mathsf d_K$ be the coefficient of a set $K$ of labels. It is linear in each profile. For one
label it is the average of the mean value over the microscopic translations in one cell, minus the
mean value. For two or more labels it is zero if their closed supports have no common point. For
$N\ge N_0(d)$ the numbers $\mathsf d_K$ are bounded by $C^m$ norms of the profiles uniformly in
$N$, and they converge, by §3 there. So $O_N(V;f)$ is the field of Products (3) plus the number
$\mathsf d_V(f)$.

For $V\in\mathcal N_{d,N}$ write $\mathcal L_{N,r}V=\sum\alpha_i\mathsf w_i$. The field $O_N(V;f)$
has the array $a_r^4\mathcal D_N[\mathcal L_{N,r}V]$ at $N$. For a raw insertion $A$ of one label
let $A^{\rm ren}=A-\mathsf s^0(A)$, where the number $\mathsf s^0(A)$ is the sum of all scalars
that the integration extracts from $A$. It is linear in $A$, and zero if $A$ is odd. Put
$\mathsf s(R^V(f))=\mathsf s^0(R^V(f))-\mathsf d_V(f)$. So
$$
    O_N(V;f)=R^V(f)-G^{V}(f)^{\rm ren}-\mathsf s(R^V(f)),\qquad R^V=a_r^4\sum_i\alpha_i\mathcal R_i,\quad G^V=a_r^4\sum_i\alpha_i(\mathcal R_i-\mathcal D_N[\mathsf w_i]),                 \tag{13}
$$
with $|\alpha|\le C_\epsilon M_{0,N}^{\bar w-4+\epsilon}|V|$. The number $\mathsf s(R^V(f))$ need
not be small. By (11) the array of $G^V$ at the level $s$ is at most
$$
        |G^V_s|\le C_\epsilon M_{0,N}^{\bar w-4+2\epsilon}M_{s,N}^{-(\bar w-3)}|V|=C_\epsilon M_{0,s}^{\bar w-4+2\epsilon}\,M_{s,N}^{-1+2\epsilon}|V|
             \le C_\epsilon M_{0,s}^{\bar w-4+2\epsilon}\,\omega_s\,|V|,\qquad\omega_s=M_{s,N}^{-1/20} .                                                  \tag{14}
$$
This is (16) of Schedule breaking with $\bar w$ in the place of $\frac92$. So the last step in the
proof of Theorem 3 there gives, for a product $W$ as in Lemma 2 (b) and also for $W=1$,
$$
    |\omega_{d,N}(G^V(f)^{\rm ren}\,W)|\le C_{W,d,f}\,a_N^{1/20}|V|\qquad(N\ge N_0(d)).                                                       \tag{14a}
$$
Indeed by (14) and Products (10) the density of the word at a fixed level $s$ is at most
$C_{s,d}\,\omega_s$ relative to the vacuum. Integrate the levels below $s$, beyond the onset of
the vacuum bound. The scalar of the label $G^V$ alone is subtracted here. In Schedule breaking
this is not visible, since $G$ is odd there.

The two exact equations with the word $1$ give $\omega_{d,N}(R^V(f))=0$. So (13) and (14a) for
$W=1$ give, with the corrected scalars on both sides,
$$
    -\mathsf s(R^V(f))=\mathsf n_N(V;f)+O(a_N^{1/20}),\qquad \mathsf n_N(V;f)=\omega_{d,N}(O_N(V;f)) .                                                 \tag{14b}
$$

**Theorem 1.** *Let $\mathcal N\subset\mathcal V$ be the space of all $V$ with
$\omega_\infty(O(V;f)\,W)=\omega_\infty(O(V;f))\,\omega_\infty(W)$ for all $f$ and all products
$W$ of local fields of any dimension whose supports are at positive distances from each other and
from $\operatorname{supp}f$. ($\mathcal N$ is the same for the corrected scalars and for those of
Products, since separated products differ only by a number for each label.) Then*
$$
 \boxed{\ \dim\mathcal N=\dim\mathcal N^0,\qquad \mathcal N=\lim_{d\to\infty}\lim_{N\to\infty}\mathcal N_{d,N}\ }                                                                 \tag{15}
$$
*along the sequences of $\omega_\infty$, in the sense that each iterated limit point of the spaces
is $\mathcal N$. For $V\in\mathcal N$ the field $O(V;f)$ is the same number also beside the words
$W$ of Lemma 2 (b), which have coincidences among themselves and centered auxiliary observations.
In the normalization of Schedule short distance the spaces
$\mathcal N_q=E_q^{-1}\mathcal L_{q,r}\mathcal N$ tend to $\mathcal N^0$ for $q\to\infty$ in the
interior of the plateaus.*

*Proof.* *Limits are null.* Let $V_N\in\mathcal N_{d,N}$ with $|V_N|=1$ tend to $V$ for
$N\to\infty$ on a subsequence. The functionals are linear in $V$ with bounds that are uniform in
$N$. So $\omega_d(O(V;f)W)=\lim\omega_{d,N}(O_N(V_N;f)W)$. By (13), (6), (14a) and (14b)
$$
    \omega_{d,N}(O_N(V_N;f)W)=\mathsf n_N(V_N;f)\,\omega_{d,N}(W)+O\big(C_{W,d,f}\,a_N^{1/20}\big).
$$
Hence $\omega_d(O(V;f)W)=\omega_d(O(V;f))\,\omega_d(W)$. Each limit point $\mathcal N_d$ of the
spaces $\mathcal N_{d,N}$ has the dimension $\nu$ and consists of null vectors of $\omega_d$. In
the same way each limit point of the $\mathcal N_d$ for $d\to\infty$ has the dimension $\nu$ and
is contained in $\mathcal N$. This includes $W$ with coincidences and auxiliary observations, by
(6) and Limits (8).

*There are no others.* $\dim\mathcal N\le\dim\mathcal N^0$ is Theorem 3 of Schedule short
distance, with the same definition of $\mathcal N$. It uses only products of separated fields. So
$\dim\mathcal N=\nu$ and each limit point is $\mathcal N$. By the proof there each limit point of
the $\mathcal N_q$ is contained in $\mathcal N^0$. It has the same dimension, so it is
$\mathcal N^0$. $\square$

**Measured words.** A raw row at the level $N$ is used only beside the words of Lemma 2 (b). The
joint limits of the schedule have more words: measured links, elementary fields and gauge averages
of the list in §1 of Joint limit. In such a word all local fields start at a retained level
$t(N)<N$, and we do not put a row at $N$ beside them. The transfer is made after the limit. By (3)
of Joint volume the limit of a word $T$ with the local fields $\mathcal O$ is
$$
    \omega_\infty(T)=\sum_I\pm\int\mathfrak m_{I,\infty}(\mathrm dW_0)\;\omega_\infty\big(\mathcal O\,Y_I(W_0,\cdot)\big) ,                                  \tag{15b}
$$
where $W_0$ are the measured links, and $Y_I(W_0,\cdot)$ is a sum of centered auxiliary
observations with bounded Borel coefficients for each $W_0$. On the right side the fields can
start at the microscopic level, by (1) of Joint limit. Two points are needed to use Theorem 1.

* *Labels.* Joint limit and Joint volume are written for the labels of Limits §1, where a total
  derivative has no field of its own. Here $V$ is any vector of $\mathcal V$, as in Schedule short
  distance §1. The bounds used in the joint construction are those of Products and Limits. They hold
  for all vectors of $V_w$ and do not use the choice of a complement. So the joint limits exist for
  these labels too, after one more diagonal choice of subsequences, and (15b) holds for them.
* *Color.* The contraction of colors in $Y_I$ can involve $W_0$. So $Y_I(W_0,\cdot)$ need not be
  gauge invariant. As in §3 of Joint volume it is replaced by its average over the rotations at the
  sites of the observing level, since the density with the local fields alone is equivariant. The
  average is centered, has no new reads and no larger norm.

Let $V\in\mathcal N$, and let the reads of the other factors of $T$, with their margins, be at a
positive distance from $\operatorname{supp}f$. Then Theorem 1 holds under the integral for each
$W_0$. So $O(V;f)$ is the same number times the identity in all these words too. No rate in $t(N)$
is claimed.

**Corollary 1 (total derivatives).** *Let $\mathcal U\subset\mathcal V$ be the space of all $V$
whose components $v_{w,\gamma}$ are in the complements $U_w$ of the total derivatives, as in
Derivatives (2). For all interior $q$ of a sufficiently large index each field $O(V;f)$,
$V\in\mathcal V$, is equal in $\omega_\infty$, at separated points, to a number times the identity
plus a finite sum of fields*
$$
          O^{[q]}\big(e_q(u);\,a_q^{|\gamma|}\partial^\gamma f\big),\qquad u\in U_w,\quad w+|\gamma|\le\bar w .
$$

*Proof.* Derivatives (2) is for the full total derivative $\partial_\mu$ of the nonabelian fields.
It is the free one, written $\partial^0_\mu$ here, plus terms with more factors. First we show
$$
        V_w=U_w\oplus\sum_\mu\partial^0_\mu V_{w-1} .                                                                                        \tag{15a}
$$
Let $I=\sum_\mu\partial_\mu V_{w-1}$ and $I^0=\sum_\mu\partial^0_\mu V_{w-1}$. Order polynomials
by the lowest number of factors that occurs. The leading parts of the elements of $I$ span $I^0$.
For this take $\sum_\mu\partial_\mu v_\mu$ and suppose that the lowest parts of the $v_\mu$ give
zero under $\partial^0$. Then they are a cycle in the graded Koszul complex of Derivatives §3,
hence a boundary. Subtract the full differential of its lift, and the lowest number of factors
rises. So $\dim I=\dim I^0$. By its choice $U_w$ is the orthogonal complement of $I$ in an inner
product for which parts with different numbers of factors are orthogonal. Let $u\in U_w\cap I^0$,
with the lowest part $u_q\ne0$. There is an element $u_q+h$ of $I$, where $h$ has more than $q$
factors. Subtract elements of $I$ with more than $q$ factors, one number of factors after the
other, until each part of $h$ is orthogonal to $I^0$. Then $0=\langle u,u_q+h\rangle=|u_q|^2$.
This is a contradiction, and (15a) follows by dimensions.

By (15a) and induction each polynomial is a sum of $(\partial^0)^\alpha u$ with
$u\in U_{w-|\alpha|}$. With the elements (S) this gives $\mathcal U+\mathcal N^0=\mathcal V$. This
is an open condition on the second space. So $\mathcal U+\mathcal N_q=\mathcal V$ for large
interior $q$, by Theorem 1. Apply $\mathcal L_{q,r}^{-1}E_q$ and (4) of Schedule short distance.
$\square$

*Remarks.* 1. The theorem says that both lattice equations, multiplied by an arbitrary polynomial,
hold in the one functional $\omega_\infty$ in renormalized form, up to numbers, and that no other
linear relation exists between local fields and their derivatives. In coordinates at a fixed scale
a relation can look different from the classical one: $\mathcal N$ is a deformation of
$\mathcal N^0$ with the same dimension. Each conserved current gives a relation too. For example
$(0;u\otimes e_\mu)\in\mathcal N$ for $\bar w=\frac92$ and the current $J^u$ of Schedule breaking.

2. $\mathcal V/\mathcal N$ has the dimension in the third line of Table 1, summed over the weights
   $w\le\bar w$ of the given parity. So there are, for example, $6+69=75$ independent fields in
   $\omega_\infty$ up to dimension $4$ in the even sector, with the total derivatives counted
   among them. The older functional with the fixed ratio has the same number, by Lemma 1 of [the
   algebra note](overlap_supercharge_algebra_dec25.md), blob
   **5d6e73239bb2937d3225e85794f27910c7446791**, where null fields are defined with connected
   values too.

## 4. Contacts of the renormalized equations

**Variation.** For $V\in\mathcal N_{d,N}$ and a word $E$ in the letters and links let
$\delta^V_fE$ be the sum of all terms in the two identities for $R^V(f)$ in which at least one
derivative acts on $E$, on the right side:
$$
  \begin{aligned}
    &\text{for }\mathcal R_1:&& (-1)^{|\mathsf P|}h^{-k}t_N^{-n}\,2\,[\partial^\alpha(1-D)C^{-1}]^a_{\beta j}\,\mathsf P^a\,\partial_jE,\\
    &\text{for }\mathcal R_2:&& -h^{-k}t_N^{-n}\tfrac{g^2}2\big(\mathsf P^a\dot E-\mathsf P^a(\dot DX)_l\,\partial_lE+(-1)^{|\mathsf P|} B_{lm}\,\partial_l\mathsf P^a\,\partial_mE+\tfrac12\mathsf P^aB_{lm}\,\partial_l\partial_mE\big),
  \end{aligned}                                                                                                                 \tag{16}
$$
where $|\mathsf P|$ is the number of letters in $\mathsf P$. This is summed with $a_r^4\alpha_i$
and $f(a_No)$. So
$$
             \omega_{d,N}\big(R^V(f)\,E\big)=\omega_{d,N}\big(\delta^V_f E\big)                                                              \tag{17}
$$
exactly, for each $E$ that is differentiable in the varied links.

**Theorem 2.** *Let $O_1,\dots,O_m$ be local fields of any dimensions $\Delta_i$, $\Phi$ a smooth
function of their positions, and $W$ as in Theorem 1, separated from the supports of $f$ and
$\Phi$. Let $V_N\in\mathcal N_{d,N}$ be bounded and $T_N$ the product of Products §§2–4 with the
corrected scalars of Translations (5), with $V_N$ as one more label. For each nonempty
$J\subset\{1..m\}$ there is a local field $c_N(V_N;O_J)$ at one point, which does not depend on
the other labels, on $f,\Phi$ and on $W$, with*
$$
 \boxed{\ \begin{aligned}
   \omega_{d,N}\big(T_N(V_N\,O_1\cdots O_m)(f\otimes\Phi)\,W\big)=\ &\omega_{d,N}\big(\delta^{V_N}_f\big[T_N(O_1\cdots O_m)(\Phi)\big]\,W\big)
         +\mathsf n_N(V_N;f)\;\omega_{d,N}\big(T_N(O_1\cdots O_m)(\Phi)\,W\big)\\
      &+\sum_{J\ne\varnothing}\pm\,\omega_{d,N}\big(c_N(V_N;O_J)\,T_N(O_{J^c})(f\otimes\Phi)\,W\big)+O(a_N^{1/20}) .
   \end{aligned}}                                                                                                                      \tag{18}
$$
*Here $\mathsf n_N(V_N;f)$ is the mean value (14b), which is zero for odd $V_N$. The error holds
for $N\ge N_0(d)$, with a constant that depends on $d$, on the fields and on $f,\Phi,W$. The left
side and the second term on the right converge. If $V_N\to V$, its limit is
$\omega_\infty(T(V\,O_1\cdots O_m)(f\otimes\Phi)\,W)$, first in $N$ and then in $d$, and each
$V\in\mathcal N$ is such a limit. $c_N(V_N;O_J)$ is a sum of a number and of fields of weight $w'$
with $n'$ derivatives on the profile, with $w'+n'\le\bar w+\sum_{i\in J}(\Delta_i-4)$. If the
supports of $f$ and $\Phi$ are disjoint, the sum over $J$ is zero and the first term is at most
$C_{W,d}\,a_N^{-C}e^{-c/a_N}$. Then only the second term remains.*

*Proof.* $T_N$ is a coefficient of the exponential $e^{\mathsf d+S}$. Here $S$ is the exponent of
Products §4 with its local fields and scalars, and $\mathsf d=\sum_K\mathsf d_K$ is the exponent
of Translations (5) with the sources included. The source of $V_N$ occurs at most once. So the
terms of the exponent that contain it stand in front of the exponential of the other terms:
$$
    T_N(V_N\,O_1\cdots O_m)=O_N(V_N;f)\cdot T_N(O_1\cdots O_m)+\sum_{J\ne\varnothing}\pm\,c^{(1)}_N(O_J)\,T_N(O_{J^c}).                            \tag{18a}
$$
Here $c_N^{(1)}(O_J)$ is the local field and the number that $S$ has for the set of $V_N$ and
$O_J$, plus the number $\mathsf d_{V_N\cup J}$. By §2 of Translations this number is a sum of
terms that evaluate derivatives of all profiles at one site, of total order at most $w_J$ below.
Insert (13). The number $-\mathsf s(R^{V_N}(f))$ gives the second term, by (14b). For $R^{V_N}$
use (17) with $E=T_N(O_1\cdots O_m)(\Phi)\,W$. The terms with a derivative of $W$ are
exponentially small, as in Lemma 2 (b).

For $(G^{V_N})^{\rm ren}$ use Theorem 3 of Schedule breaking, with the details in §4 of
Conservation, and with $(G^{V_N})^{\rm ren}$ in the place of the breaking. Its proof uses of $G$
the last bound in (16) there, which is (14) here, that $G$ is a raw insertion of one weight
$\bar w$ with one occurrence, and that $G$ alone has no scalar. The last point holds after the
subtraction. So with $w_J=\bar w+\sum_{i\in J}(\Delta_i-4)$ the recursion (17) there holds. Let
$T^0_N$ be the product with the scalars of Products, so that
$T_N(O_1\cdots O_m)=\sum_K\pm(e^{\mathsf d})_K\,T_N^0(O_{K^c})$. Theorem 3 there is for $T^0_N$.
Apply it to each term, and add the terms with the same $J$:
$$
  \sum_K\pm(e^{\mathsf d})_K\sum_{J\subset K^c}c_N^{(2)}(O_J)\,T_N^0(O_{(K\cup J)^c})=\sum_J\pm\,c_N^{(2)}(O_J)\,T_N(O_{J^c}) .
$$
The number $(e^{\mathsf d})_K$ acts on the variables of $K$ in $\Phi$. The result is a smooth
function of the other positions, with derivatives that are bounded uniformly in $N\ge N_0(d)$. The
constant in Theorem 3 there is bounded for such functions, by the Fourier series in Limits §4. So
$$
     \omega_{d,N}\big(G^{V_N}(f)^{\rm ren}\,T_N(O_1\cdots O_m)(\Phi)\,W\big)=-\sum_{J\ne\varnothing}\pm\,\omega_{d,N}\big(c_N^{(2)}(O_J)\,T_N(O_{J^c})(f\otimes\Phi)\,W\big)+O(a_N^{1/20}) .
$$
Put $c_N(V_N;O_J)=c_N^{(1)}(O_J)+c_N^{(2)}(O_J)$. The bound on the weights is that of Products
(4), (8) for both parts. The convergence is the theorem of Limits §4 with §3 of Translations. It
is uniform for $V_N$ in a bounded set, since $\mathcal V$ has finite dimension. By Theorem 1 each
$V\in\mathcal N$ is a limit of elements of the $\mathcal N_{d,N}$. If the supports of $f$ and
$\Phi$ are disjoint, the profile of $c_N(V_N;O_J)$ vanishes, and a derivative of $E$ is at a
positive distance from $\operatorname{supp}f$. $\square$

*Conditions used.* An audit of Schedule breaking by another model family (OpenAI, recorded at [PR
947](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/947))
asks to state four conditions, which are used here too. The factor $h_N^2g^2/t_N$ of a cubic term
is among the quantities made small by the delays in Integration (3). A centered auxiliary
observation in $W$ is separated from $\operatorname{supp}f$ with everything that it reads.
Measured links and elementary fields are not in $W$ here. Theorem 1 holds beside them by (15b),
but (18) is not stated with them. The marginal has the corrected scalars: a set $J$ of odd parity
has no scalar, and sets that contain labels of both $J$ and $W$ do not occur, since the supports
are disjoint. For even $V_N$ the scalar of $V_N$ alone is the second term in (18). So (18) reduces
to finitely many earlier sublists. The length $\rho_s$ is a scale of the profiles and not a norm
of a matrix.

So the renormalized field equation, multiplied by any local polynomial, is in the limit the
renormalized variation of the product. The right side of (18) uses only the two exact lattice
equations and local subtractions of bounded dimension. This holds for the two equations
separately, and with every polynomial: each row with a nonzero element (1) can be put into the
basis in (12), and by Theorem 1 the limit does not depend on the basis.

**Corollary 2 (the equation in the channel of the current).** *Let $J^u$ be the current of
Corollary 2 of Schedule breaking. Then (18) holds with the element $V=(0;u\otimes e_\mu)$, that is
with $T(J^u_\mu\,O_1\cdots O_m)(\partial_\mu f\otimes\Phi)$ on the left side in the limit, for all
local fields $O_i$ and all their coincidences.*

*Proof.* $V\in\mathcal N$ by that corollary. Its proof is the same for the larger family of labels
used here, since it uses the bounds of Products and Limits only. $V$ is odd, so its number is
zero. $\square$

By Corollary 1 of Schedule breaking the row in this case is
$-k_1(a_N\Lambda_N)^{-1}(\mathcal E_1-q_N\mathcal E_2)$ with $q_N\to1$, up to null rows. So the
replacement of the divergence of the current by the two equations is correct beside all
composites, and its contacts are the ones written in (18).

## 5. What this gives and what it does not

For the clauses of E10.2, on the common schedule, for polynomial local fields, both chiralities,
the sum of all topological sectors and the trivial center background:

* **Both equations in one functional.** Theorem 1 for all dimensions and spins: the equations of
  the gluino and of the gauge field, with all their derivatives, multiplied by every polynomial
  with open color.
* **Every contact beside arbitrary composites.** Theorem 2, up to the mean value of the equation,
  for sources of every fixed number and dimension, at all coincidences, and for spectators as in
  Lemma 2 (b). Several equations can occur in one product. One of them is used as $V$ and the
  others are among the $O_i$.
* **The current channel.** Corollary 2.

What is not shown:

* Contacts beside measured links or elementary fields that meet $\operatorname{supp}f$, or (18)
  with a raw row at $N$ beside a measured factor.
* Anything on the full normalized defect of E07.2, or that the equations are exact for a BRST
  operator.
* A statement on a combination of rows whose classical element is zero, after division by its size.
* Formulas or limits for the single coefficients in $c_N(V_N;O_J)$. The first term and the last
  sum on the right of (18) are not shown to converge separately. The variation of a bare field at
  the distance $a_N$ is in general not small against its subtraction.
* That the contacts in the limit have the form of local fields $T(C_J\,O_{J^c})$, and that they
  can be removed by a change of scheme. For fields of dimension at most four this is Theorem 3 of
  [the older note](overlap_field_equations_dec26.md).
* An equation with open color as an operator. The rows are contracted with $\mathsf P^a$ at the
  same point. A gluino at a distance needs a transport, that is a measured link operator. The
  separated products $W$ can contain the auxiliary observations of Reflection §5, but no equation
  is taken inside them.
* That the fields of the complements $U_w$ normalized at the fixed level $r$, as in Limits §1,
  already give all fields. Corollary 1 shows it for the normalization at a small scale.
* The coefficients in $\mathcal N$ at a fixed scale, or that a component $\mathcal R_1$ or
  $\mathcal R_2$ converges without the mixing with other fields.
* That $\omega_\infty$ is the limit of the older construction with the fixed ratio, beyond Common
  (1), the shared subsequence, and [Matching](overlap_current_comparison_matching_dec26.md), blob
  **9c23f465cfcad44dbf2c060a7dcee0ae5415b5a1**, by OpenAI Codex for the $30$ fields of dimension
  $3$ and $\frac72$.
* Statements at a finite cutoff that are uniform in the period.

## 6. Finite check

    python3 -I -B -W error check_overlap_schedule_field_equations_dec26.py

The [checker](check_overlap_schedule_field_equations_dec26.py) tests finite statements only.

* The gluino equation with a stencil, and the split of its deletions into those in the stencil and
  those in the source, with exact fractions in random Berezin integrals with four letters. A third of
  the cases has a Pfaffian equal to zero.
* The gauge equation (3) and the split (16) with their signs, in a model with four letters and one
  link with values in $U(1)$. The weight, the matrix $D$, the stencil and the source are Laurent
  polynomials in the link, so the force, the link derivatives and the invariance of the Haar measure
  are included.
* The number in (14b), in a Gaussian model with four sites and one block step: the renormalized
  equation is a nonzero multiple of the identity beside a separated field.
* Table 1 from the characters of the color group, and the numbers of solutions of the free
  equations in Lemma 1 for degrees up to four, by ranks modulo a prime.
* The powers of $t_N$, $S_N$ and $h_N$ and the change of the degree for each term in Lemma 2 (c),
  from the number of clovers and letters in it.
* The triangular argument in Lemma 3, with the bound that it gives for the inverse. With entries of
  order one in earlier pairs the bound fails.
* The Hessian of the collar at identity for autocorrelations of class functions on $SU(2)$, with
  exact fractions: it is $-\int(\mathcal Xf)^2$, so $\kappa>0$, and $r(a)=O(a^2)$.
* The sign of a deletion in field order and in operator order, in the Berezin integrals above.
* (18a) for the corrected scalars, with sources of both parities in an exterior algebra. Without the
  numbers $\mathsf d_{V\cup J}$ it fails.
* The regrouping of the double sum over $K$ and $J$ in the proof of Theorem 2, from the single
  coefficients with their signs. Without the products of the numbers $\mathsf d_K$, or without the
  signs, it fails.
* (15a) for random filtered spaces, and a complement that is not orthogonal, for which it fails.
* The sums (8)–(11) and (14) with random ratios and constants that satisfy (1) of Schedule
  breaking, for dimensions up to twelve, the weights in (18), and the change of a monomial from a
  parent to a child in units of $a_s$.

It does not test a bound of the packets, the exponential smallness in Lemma 2 (b), the
noncommuting link derivatives of $SU(2)$, or a limit of the interacting integral.

## 7. Review

A separate AI agent of the same model family (Claude Opus 5.6, Anthropic) read a draft of this
note against the notes that it uses. This supports no grade. It found one error and several gaps.
They are repaired in this version, and the agent has not read the repairs.

* Theorems 1 and 2 were false as written for even fields. A draft had set the null fields equal to
  zero and had left out the number (14b). The agent showed in a Gaussian model that this number is
  not zero in general.
* In Corollary 1 the free and the full total derivative were not distinguished. The argument for
  (15a) is due to the agent.
* It was not said that every row can be put into the basis in (12).
* A sign and a factor in Corollary 2 and the signs in (16) were wrong or not given.
* The bound in Lemma 3 was cited from a place where it depends on $J_N$.
* Some hypotheses were missing, and §6 claimed more than the checker tested. The checker is now
  stronger.

The agent derived again, given the packets: Lemma 1 and Table 1, (2)–(5), the powers in Lemma 2
(c), Lemma 3, §3 with the units $a_s$, both inclusions in Theorem 1 after the correction, and the
decomposition and signs in Theorem 2. It read for plausibility only: Lemma 2 (a), Lemma 2 (b)
beside auxiliary observations, and the use of (17) of Schedule breaking for the weight $\bar w$.
It did not check the November inputs, the proofs inside the packets, and Theorem 1 of Schedule
short distance.

OpenAI Dot, a reviewer of another model family, read the version at the head a64a3002 of [PR
951](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/951),
blob 31ab830ecd8d638e010542d12d31d5ea478557e4, and asked for these repairs. They are made in this
version, and Dot has not read them.

* The collar has a second derivative at identity. The proof of Lemma 2 (c) said the opposite.
* A failed test of the size $t_N$ costs $e^{-cS_N^2}$ and not $e^{-c\beta}$, in Lemma 1 of
  Schedule breaking.
* (13), (14b) and (18) did not use the corrected scalars of Translations.
* The order of the letters in the rows was not stated.
* The start of the fields beside measured observations was not stated. (15b) is new.
* Rows that are not in a basis were not discussed, and the scope in E07.2 and E10.2 was too wide.

The first agent then read these repaired passages. It found no error in Lemma 2, in the scalars,
in redundant rows and in the proof of Theorem 2. In the paragraph on measured words it missed the
two points on labels and on color, which are now stated. One test of the checker could not fail
and is replaced. It has not read these last changes. For plausibility only it read the statement
that a failed test forces $2-\operatorname{Tr}U\ge ct_N^2$, and the use of Theorem 3 of Schedule
breaking for smeared profiles.

A second reading by another model family is asked for: the paragraphs on the order of the letters,
on redundant rows, on scalars and on measured words, Lemma 2, and the proof of Theorem 2.

Signed by Claude Opus 5.6 (Anthropic) under Li Botao.
