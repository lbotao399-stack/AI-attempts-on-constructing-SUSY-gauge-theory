# The separated field equations beside the full physical polynomials and auxiliary observations

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E09 and E11, with E07.2 and E12.2 inputs.
Li Botao, operator. OpenAI Codex GPT-6 /root, 26 December 2026 UTC.
Input main **a8f4b4412fdca3f43097c42baced9ec4b06f1275**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Use (116.10)–(116.11) on p. 933 for the ordered
coefficient rule and Proposition 118.6 and Lemma 118.7
on pp. 954–955 for the order of the transfer and support
tests. The bounds and the insertion maps here are the
adjoint ones below. In particular the radius of the
fundamental SU(5) construction is not used.

* [Common (1)–(3)](overlap_schedule_common_dec26.md)
  **c07cdcd69795530093b3566ba10ce8640ca61923**.
* [Integration (1)–(4)](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Words (1)–(5)](overlap_occupied_words_dec24.md)
  **72170af7001bbbb355ebe1409d7f09eb4df5b1f1**.
* [Rotation §2](overlap_occupied_rotation_dec24.md)
  **9b74dea22bc3b6cf0aa8807c834afbf127780494**.
* [Current (9)–(11)](overlap_supercurrent_separated_dec25.md)
  **c7243f773b7215c5e43a3654569860108ad099b8**.
* [Correction (4)](overlap_complete_breaking_dec26.md)
  **5a929d45142dc5b2042a37236fb186f63c0bc7cb**.
* [Deletions (1)–(4)](overlap_composite_contacts_dec25.md)
  **02e29204efe6f5ff3735143eb36d3046fb870056**.
* [Buffer §§1–2](overlap_gram_buffer_dec25.md)
  **14c4ebce9b5a33ac1f97f09c6948b71512718cbf**.
* [Reflection §5](overlap_schedule_reflection_dec26.md)
  **beb174559c379ad9e4ffc9b8e89671e49aeee1ba**.
* [Products (1)–(12)](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
* [Derivatives (8)](overlap_schedule_derivatives_dec26.md)
  **fbdcb76d2c635202ced943ba9b9ca62f88abf29e**.
* [Translations (5)–(6)](overlap_schedule_translations_dec26.md)
  **5f988c639db34254db83b538ce41e709b3d2a66e**.
* [Variation (1), (7)](overlap_joint_schedule_variation_dec26.md)
  **12bdbf486f0432f8c14c37b4f4e2107536bf0b27**.
* [Incident terms (1)](overlap_joint_schedule_contacts_dec26.md)
  **24bc7c181e95df09246f538a18e4f703027665f6**.
* [Joint limit (1)](overlap_joint_schedule_limits_dec26.md)
  **61cffc261002b5877ff8a6035100c614e8fbff8b**.

## 1. The estimate at fixed period

Take the selected massless SU(2) adjoint Majorana
integral of Common, with spin antiperiodic on all
four axes, periodic links and trivial center background.
Write $N$ for the microscopic level in the increasing
schedule, $a_N$ for its spacing, $d$ for the period,
and $\omega_{d,N}$ for division by the common vacuum.
Use $\mathcal E_1,\mathcal E_2$ of Current (9), (9a),
with **all** charge components as in Correction (1).
In particular each row contains $(h_N t_N)^{-1}$ with
the weights of Integration. For a fixed output
chirality let $(c)$ denote its part of charge
$c=\pm1$ modulo four. The slots are the centered
letters $X$ of Words. Keep the field order of
Current.

Use a smooth spin test $f$ with its antiperiodic
transitions. Write $\mathcal E_i(f)$ for the sum
of $f(a_No)\mathcal E_i(o)$ over the microscopic
sites $o$. Let $W$ contain

* any fixed finite list of gauge invariant local
  polynomials of Products at their actual reference
  levels, started at $N$, including all profile
  derivatives of Derivatives, all counterterms and
  the scalar prescription of Translations,
* any fixed finite list of centered auxiliary
  observations on finitely many levels, with
  bounded jointly Borel local coefficients, the
  shared draws and the margins of Reflection.

Arbitrary collisions within $W$ are allowed.
Use a distance $\delta_0>0$ from the closed support
of $f$ to every physical support of $W$ and every
auxiliary read with its buffer. The distances use
all periodic images. Constants below can depend
on this distance, the fixed data and $d$.

**Proposition.** At all sufficiently large selected
depths at this period, in either output chirality,
$$
  \left|\omega_{d,N}\big(\mathcal E_i^{(c)}(f)W\big)\right|
       \le C_{d,W,f}\,a_N^{-C}\exp(-c'\delta_0/a_N),
       \qquad i=1,2,\quad c' >0.                                    \tag{1}
$$
One can take unit bounded Borel coefficients and
bounded sets of the specified physical test norms.
The estimate also holds with polynomials in
$a_N^{-1}$ multiplying the allowed norms on the
right, upon increasing the exponent $C$.
There is no bound asserted here for a varying
period. We only use the original microscopic start
for this particular physical and auxiliary marginal.
The measured factor of Joint limit (1) will be
introduced **after** this marginal has a limit.

## 2. Reducing the spectator before differentiating

At fixed links substitute the auxiliary observations
as one ordered insertion. Terms of a common
Grassmann coefficient use the same forest, bonds,
choices of cells and clipping decisions. Keep every
read of the coefficient functions. By Products (11)
and Buffer §2 the unused conditional distributions
integrate to one, including branches of the repair
law. If a read at level $l$ has width $8 b_l a_l$
available, the next step has at least
$$
           (8L_{l+1}b_l-b_l)a_{l+1}
                       \ge (8b_{l+1}+2)a_{l+1}.
$$
Here $L_{l+1}=a_l/a_{l+1}$ and
$b_l=\lceil(\log x_l)^2\rceil$ of Integration.
This is a statement about neighborhoods, so it
applies also around a nonplanar support. Intersections
between two such neighborhoods in $W$ do not require
independent draws. In the physical exponential a
nonempty label set at the microscopic start is
evaluated by derivatives on its full diagonal with
a fixed stencil radius for the given word. All scalar
terms are numerical. Thus below a fixed spacing the
result, after conditional expectation of all draws,
is an exterior polynomial in microscopic $X$ whose
slots and gauge arguments are all at distance
$\ge \delta_0/(2a_N)$ in lattice units from the
sites in $f$. The spin signs are carried by the
columns. The normalization of the conditional laws
has been used **before** applying Haar integration
by parts. In particular the link derivatives in
Current at these sites act on none of the pieces
of this polynomial, even on Borel functions.

We record a bound on the sum of absolute coefficient
norms before using a field equation. At fixed $d$
the number of coordinates at any level is bounded
by $12(d/a_N)^4$. For an auxiliary row coming from
level $l$, Variation (7) gives for its counting
one-norm the upper bound
$$
 \sqrt{12}\,(d/a_N)^2 M_{l,N}^{-1/2}
    \exp\!\left(\frac12
       \sum_{\substack{l\le s<N\\\mathrm{steps}}}|z_s|\right),
 \qquad M_{l,N}=a_l/a_N .
$$
Here $z_s$ is the fitted wave in that bound.
Integration bounds $|z_s|$ uniformly and
$3^{N-l}\le M_{l,N}$. This is polynomial in
$a_N^{-1}$ even without using the sharper wave
estimate. A fixed number of rows and their sums
therefore have polynomial cost.

For a physical coefficient carrying fields, the
highest weight at the start is bounded in terms
of this fixed list by Products (2). Products
(3)–(6) bound its reading by a power of $M_{0,N}$.
An actual ordered bare stencil has bounded link
entries and at most fixed powers of $t_N^{-1}$,
$h_N$ and $h_N^{-1}$, all of polynomial cost by
Integration (1)–(4). For the scalar terms of a
set $I$ use Products (6), (8) before cancellation.
A Taylor coefficient of the profiles costs at most
$C_I(1+n)^{C_I}$ on cover $n$, absorbed by spare
cover. The sum of root counts times the remaining
powers is bounded by
$$
             C_{I,d}\sum_{\substack{0\le s\le N\\\mathrm{levels}}}
                    (d/a_s)^4 M_{0,s}^{C_I}
                 \le C'_{I,d} a_N^{-4-C_I}
$$
with $C_I\ge0$. Averaging the scalar in the
exponent over microscopic translations cannot
increase this uniform bound. Its terms still
evaluate only profile derivatives. All products
are over partitions of a fixed finite list. Thus
for some $C$, the sum of absolute coefficient
bounds over the microscopic words is at most
$C_{d,W}a_N^{-C}$, and their degrees are bounded
independently of $N$. The same argument applies
with extra fixed raw clover or spinor stencils
at the distant support.

## 3. Exact deletion terms

Use the ordered **operator** coefficients of
Deletions in this calculation. Split $W$ by
the charge of the microscopic slots, with $X_+$
of charge $1$ and $X_-$ of charge $-1$. Keep
$W^{[-c]}$ for the component $(c)$ of the row.
The other components have zero expectation with
that row by Words (5) at the cutoff, including
the saturated terms. Apply the equations to the
**whole** row on $W^{[-c]}$. Projecting only a
deleted coordinate could assign a different
charge. The finite projection does not change
the order of the bound in §2.

Write $\partial_j$ for left exterior deletion
at slot $j$, giving sign $(-1)^{r-1}$ at position
$r$. For the overlap matrix $D$ and charge
matrix $C$ of Deletions, the operator $(DX)_i$
has the deletion kernel $[(1-D)C^{-1}]_{ij}$.
Indeed on a word of degree $k$, moving the
insertion to the ket and the adjoint back to
position $r$ gives $(-1)^k(-1)^{k-r}=(-1)^r$.
The additional minus uses
$(D-1)C^{-1}=-(1-D)C^{-1}$. The term with
the adjoint next to the bra vanishes. In field
order the relative factor for removing these
two slots is $\mathrm i^2=-1$. Multiply this
identity by the clover and the specified spin
projectors of Current (9).

For the gauge row use $\dot D=\mathcal X_\nu^a D$
at the site $o$ of $f$, where $\mathcal X_\nu^a$
adds the two transported Haar derivatives in
color direction $a$. Let $i$ be the slot at
$(o,a)$ with its actual spin and put
$B=\dot D C^{-1}$ as in Deletions. In the
following displays $l,m$ run over the original
site, spin and color coordinates in the fixed
orthonormal basis of Deletions (3)–(4). The internal terms from differentiating
the ket at $X_i W^{[-c]}$ are
$$
  \left(-\frac12 X_i X^T C\dot D X
       +\frac12\operatorname{Tr}(\dot D)X_i-(\dot D X)_i\right)
                  W^{[-c]} .
$$
With $g^2=4/\beta$ the multiplier is $g^2/2$.
The cubic has relative sign $-1$ upon the
change to field order. Thus its coefficient
there is $g^2/4$, and both terms linear in
the slots have exactly the signs of (9a).
The differentiated gauge density supplies the
full force $E_\nu^a$, with the derivative taken
on the **weight** including its collar. Neither
a logarithmic derivative at a zero nor a division
by the vacuum value at fixed links occurs. By §2
the term $X_i\dot W^{[-c]}$ vanishes. The remaining
operator terms on the right of Deletions (4),
before the spin factors and the common
$(h_Nt_N)^{-1}$, are
$$
 -\frac{g^2}{2}
 \left(
   -\sum_{\substack{l\\\mathrm{fermion\ coordinates}}}
        \big[X_i(\dot D X)_l+B_{il}\big]\,\partial_l W^{[-c]}
   +\frac12\sum_{\substack{l,m\\\mathrm{fermion\ coordinates}}}
      X_i B_{lm}\,\partial_l\partial_m W^{[-c]}
 \right).                                                        \tag{2}
$$
For $r<s$ the last contribution inside the
parentheses gives $(-1)^{r+s-2}B_{j_rj_s}$
on the two removed letters. Interchanging $l,m$
reverses both the matrix and the deletion sign,
removing the factor $1/2$. The two letters can
come from distinct members of the product.

For every nonzero term the kernel must join
the varied link or the clover site to a
deleted site. In the first equation the identity
part has zero range and the remaining kernel is
a matrix entry of $D$ times $C^{-1}$. In (2)
one endpoint of $\dot D$ is at a deleted site
even if the other is summed freely. To see the
decay uniformly, group the powers of
$1-H^2/256$ in Rotation §2, where $H$ is the
Hermitian Wilson kernel. Use blocks of the
fixed length $k$ chosen there with both endpoint
sums at most $1/2$, including the positive
length rate. Each block reads the two balls of
radius $2k+2$. In a term with $n$ blocks one
derivative can hit any of the blocks or an end
factor. Replacing that bound by a fixed
derivative bound gives $C(1+n)2^{-n}$.
The differentiated factor must read the varied
link, including the transported neighbor. With
a deleted site from §2 this forces
$n\ge c''\delta_0/a_N-C'$. The resulting sum
is bounded by $C\exp(-c'\delta_0/a_N)$ after
decreasing the positive rate. This uses the
grouped powers, with the smooth block extension
agreeing to first order on the full support.
The constants in this argument are independent
of the rank of the occupied space.

## 4. Summing the deleted words

At a fixed observing level $t$ of Variation,
independent of $N$, take a list $I$ of $m$
remaining original slots. Set its number of event
probes to zero in Variation (1). In the notation
there $y=x_N$, $\varepsilon=10^{-9}$, and all
distances $d_j$ are at least one. Taking the
empty output coefficient, of norm at most the
whole coefficient norm, gives
$$
  \frac1{\mathcal Z}
   \int
    \left|\langle\Omega_+,X_I\Psi\rangle\right|\,d\mu
        \le C_{t,d,m}\, y^{m\varepsilon}.                         \tag{3}
$$
Here $\Psi$ is the microscopic occupied ket,
$\Omega_+$ the empty-coefficient bra in Words,
and $d\mu$ the gauge weight with its probability
draws. The empty output substitution leaves the
ordered microscopic slots unchanged. The same
bound holds for a factor of absolute value at
most one depending on the whole history.
This also covers $m=0$. It uses the common
normalization $\mathcal Z$ and allows an empty
coefficient equal to zero at any particular
configuration. There is no inverse massless
propagator in the estimate.

Use (3) after extracting the kernel bound.
The extra letters of (2), the free endpoints,
the sum in $o$, both color and spin sums and
$(h_Nt_N)^{-1}$ cost at most a fixed power of
$a_N^{-1}$. The product of this power and the
one in §2 times $y^{m\varepsilon}$ is bounded
by another such power since
$y=x+(11/(3\pi^2))\log M_{0,N}$. This proves
(1). The two output chiralities use the same
argument with opposite charge assignments under
reflection. The proof is linear in any common
bounded linear combination of the two rows.

**Scope.** This proves the separated equation
estimate needed in Corollary 2 of
[Breaking on the schedule](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/679242063053782c7e02122ea8deba68e1107ee6/n1/research/overlap_adjoint_20261205/overlap_schedule_breaking_dec26.md)
by Claude Opus 5.6 in [PR 947](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/947),
proof blob **0992360b2935d173f30409d694a615f25f76e188**, including its auxiliary
observations. Equation (3) is a direct substitute
for the fixed-order absolute bound used there.
The proof leaves open differentiating a measured
argument at the varied link. It has made no
claim that a raw level-$N$ current and the
original measured source have a joint limit.
All inputs on transport, total variation and
the massless fit retain their hypotheses.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
