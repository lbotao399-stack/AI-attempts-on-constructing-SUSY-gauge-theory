# One selected state, all local translations and the common mass threshold

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap after D08, D09 and F05.
Li Botao, operator. OpenAI Codex GPT-6 /root, 27 December 2026 UTC.
Input main **4ffdc6654be6dd5a322e5f9e842ac3e6d8c8425d**.

Use the selected massless SU(2) adjoint Majorana half-overlap,
periodic gauge, four antiperiodic spin axes, fixed smooth collar,
trivial imposed center and zero angle. Keep the positive exponent,
fixed orientation, all saturations and original single denominator.
Take the cutoff limit at fixed period before the selected period
limit. Use the selections specified below
and the hypotheses of the cited adjoint results, including
[November, Lemma 125.5](https://github.com/yang-mills-group/OpenAI-informal-20261115/blob/6ca21d98b4022263fd7f2a3de5b5913b8495ee02/continuum-yang-mills-theory.pdf),
pp. 1020–1022,
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.

For [the three application questions](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1085)
at **0dbd0f4fea2ca8d642bbb20ab43e0678c9dd2626**.
The points to check are the dimension range, the compatibility
of the selections and the dependence of the threshold.
No grading or formalization decision.

* [First boxes §1](overlap_division_small_dec24.md)
  **f96d956f87a57a263ab083e8f49b8460e0f8896c**.
* [Original §1](overlap_antiperiodic_common_dec25.md)
  **7b906167516995dad0b39bbe0d74309ae5ea4eb4**.
* [Vacuum §§5–7](overlap_vacuum_energy_zero_dec26.md)
  **d87fb1310b7d3b671f2ba9de82f79f0a4be96c0a**.
* [Common (1)–(4)](overlap_schedule_common_dec26.md)
  **c07cdcd69795530093b3566ba10ce8640ca61923**.
* [Integration §1](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Symmetry §§1, 6](overlap_schedule_symmetry_dec26.md)
  **3d37f7dc1b91786a7556e9a66f32785911267f97**.
* [Generation, Theorem 2 and Corollary 2](overlap_schedule_generation_dec26.md)
  **702d2bc52d65bc6a58f90f4540b00a5fa5a1c3b1**.
* [Algebra (5), (17)](overlap_supercharge_algebra_dec25.md)
  **5d6e73239bb2937d3225e85794f27910c7446791**.
* [Cone (4)–(6), (22), (28)–(30)](overlap_forward_cone_dec26.md)
  **d62c681a43badce702f3eccd0bf1cf00f0b3b70a**.
* [Stress (2), (5), (8)–(9), §7](overlap_stress_generators_dec26.md)
  **fab02bb6850cad013f7e8b148a10a9d72a59de5b**.
* [Operators (5)–(9)](overlap_schedule_operators_dec26.md)
  **5fdc4007b02847b5bae766d53876d553a19fee4e**.
* [Sectors (4)–(6), Theorems 1–5](overlap_schedule_sectors_dec26.md)
  **6796a9758621aeedf3eb7ae0f3dc992f681d19de**.
* [Pair (1)–(4)](../mass_gap_20261227/gap_twisted_pair_dec27.md)
  **0f4334c04f2629329b591f6da73ff810f4751549**.
* [Functional (1)–(11)](../mass_gap_20261227/gap_periodic_functional_dec27.md)
  **5b97cfa598c48f5c59d61b9f3732494cbe89a2e7**.
* [Nonvanishing (1), (5)–(11)](../mass_gap_20261227/gap_nonvanishing_dec27.md)
  **db9b5c803b8e8a260c570a14ef044d43b34a7564**.
* [Descent (1)–(9)](../mass_gap_20261227/gap_separated_descent_dec27.md)
  **a046b43518cbd0b8e5e67475ab84aad0e2a076db**.
* [Sector (1)–(9)](../mass_gap_20261227/gap_sector_dec27.md)
  **83446d92ef8b538238f644477c7d1870041ae275**.
* [Uniform (1)–(6)](overlap_gap_ward_uniform_dec27.md)
  **a2a80e3ffc7dbffc004a23dcb4d8cdf2b03a9052**.

## 1. The same two limits

Call the physical torus A. P is Pair's auxiliary torus with
periodic spin and magnetic flux in plane 12. The $P$ in the
momentum or a spectral projection below has no such meaning.

**Before the coupling selection.** Fix the two nonnegative
profiles $f,g$ of Pair with disjoint supports and positive
integrals. Include the finite support reserves of Pair before
the original ratio $L$ and the requirements of
[Band §5](../mass_gap_20261227/gap_twisted_band_dec27.md)
in the choice of the letter weight $h$. Take the reference
$x$ sufficiently large afterwards. By First boxes and
Symmetry §6 the least admissible $n_0=32\cdot3^{j_0}$ above
$C_L b(x)$, where $b(x)=\lceil(\log x)^2\rceil$, satisfies
the original lower bounds and $n_0\le3C_L b(x)$.
Write $a_s=1/(n_0 L^s)$ for the original spacings.
With $S_x=\exp((\log\log x)^2)$ take the **one** side $d$
of P specified by Pair (1). Indeed
$$
 \log\frac{x^{1/4}S_x^{-3/8}}{n_0}
 =\tfrac14\log x-\tfrac38(\log\log x)^2-\log n_0
 \longrightarrow+\infty ,
 \qquad x^{1/4}S_x^{-3/8}\le n_0d<3x^{1/4}S_x^{-3/8}.
$$
The two bounds use the least allowed power of three for
$d$ at large $x$. Keep $x,n_0,d$ fixed for both limits.

**Full-measure set.** Choose the depth sequence $(N_j)$ of
Vacuum §5 before the coupling. On $I'=[C_1,R_x/8]$ let
$e_i(\delta)$ and $H_i(\delta)$ be the limiting energy
density and deficit of Vacuum with shift index zero at
A period $3^i$ and inverse coupling $x_*=x+\delta$.
By (23) there choose increasing $i_n$ with
$$
 \int_{I'}|e_{i_n}(\delta)|\,d\delta\le2^{-n},\qquad
 \int_{I'}\sum_{\substack{n\ge1\\\mathrm{selected\ periods}}}
                 |e_{i_n}(\delta)|\,d\delta\le1 .
 \tag{1}
$$
For the positive exponent $\theta_0$ of Lemma 6(a) there,
Fatou gives
$$
 \int_{I'}\liminf_{n\to\infty}\exp(\theta_0H_{i_n}(\delta))\,d\delta
 \le\liminf_{n\to\infty}\int_{I'}\exp(\theta_0H_{i_n}(\delta))\,d\delta
 \le C .
$$
Thus $e_{i_n}(\delta)\to0$ and $\liminf_n H_{i_n}(\delta)<\infty$
simultaneously almost everywhere. Also remove the exceptional
sets of Vacuum, Theorem 1 and Original, step 2 **for this
prescribed sequence**, including the countable union of
finite-period zero sets. Now fix any remaining $\delta$.
Select a subsequence of periods with bounded deficits.
Omit the finitely many periods below $d$. The energy limit
is unchanged. At each retained period the value $e_i(\delta)$
is fixed under further cutoff subsequences by Vacuum §5
and Symmetry §6, using the nonzero limiting denominators.

**Common schedule.** Use Original, steps 3 and 4.
In Common, the requirements of Functional §§1–2, 5 on
cover reserves, one distinguished occurrence and derivative
orders enter the finite lists at each index. Include the
pre-ratio requirements before that ratio. Include the
remaining fixed-ratio constants before placing the plateau,
as in Integration (3). There is no need for one finite
threshold for infinitely many derivative orders. For the
first level of the new schedule, $s_1$ in original levels,
the side of P in sites is $d n_0 L^{s_1}$. It eventually
dominates $b_0^2$ for the new window $b_0$
since the new reference $x^2=x_*+3s_1\log L/\pi^2$ in
Common (1) grows linearly in $s_1$ (here $2$ is a scheme
label). At higher levels $n_s\ge b_s^2$ as in Functional (2).
The entrance bound can therefore also be imposed in the
infinitely recurring residue used to choose $s_1$.
At each subsequent index the subresidue of Common (4)
recurs infinitely often. Extend the preceding plateau in
whole steps to meet that index's finite entrance conditions.
This selects one common depth sequence for all periods with
exactly the original bare data. The *requirements* can be
listed in advance. The plateau positions can depend on the
selected depths and coupling.

**Fixed-period extraction.** First retain the A limits of
Symmetry §6. At each A period and depth put P at the same
$a_N$ and the **numerical A bare parameters of that pair**
of regulators, including the A normalization of every marked
column. The coupling fitted with A side $d$ is irrelevant
when the actual A side is larger. For each fixed A period
use Functional §§2–3 on a countable dense set of separated
tests in rational boxes, all finite lists of field coordinates
and all fixed interior levels. There are countably many
periods. Take nested depth subsequences for these tests and
periods, taking the $j$th retained depth from the $j$th
subsequence, larger than the preceding depth. For each
fixed period and test the tail belongs to its subsequence.
The bounds of Functional extend the limits by continuity.
Now extract in the A periods from these **fixed-period
limits**, as in Functional §§3–5. This is an iterated
limit. No estimate at one growing A period and one growing
depth replaces either limit. Both extractions preserve the
already selected A functional $\omega$ and $e=0$.

For the chiral gluino bilinear $\varphi=\mathsf M_+$ of
Algebra (13) let $\xi$ and $\xi_P$ be the respective
separated two-point constants at $\omega$ and the resulting
auxiliary functional $\omega_P$. Pair (4), Functional (8)
and Nonvanishing (6)–(10), including the estimate immediately
after (10), give at the interior lengths $r\downarrow0$
$$
 |\xi-\xi_P|\le C' r^{9/10},\qquad
 \xi=\xi_P\ge
 \frac{c_{x,f,g}}{C_x\,d^8
       \displaystyle\int_{[0,1]^4} f(y)\,d^4y
       \displaystyle\int_{[0,1]^4} g(y)\,d^4y}>0 .
 \tag{2}
$$
Here $c_{x,f,g},C_x$ are the lower pair and upper vacuum
bounds in Pair. The estimate compares the same A quotient
and A centering in both functionals. The two powers of
$d^4$ come from the two profile integrals. The value in (2)
does not require uniqueness of the extracted $\omega_P$.

Thus (2) supplies the hypothesis left in Sector (1) and
[the earlier comparison §5](../mass_gap_20261227/README.md).
The [Pair review](../mass_gap_20261227/gap_twisted_pair_review_dec27.md)
and [Functional and Nonvanishing review](../mass_gap_20261227/gap_periodic_functional_review_dec27.md)
are same-family internal AI reviews. I found no recorded
human or other-family review of that entire argument in
the cited tree or the discussion of
[PR 1075](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1075).

## 2. Translations without a dimension restriction

Use the Hilbert space $\mathcal H$ of $\omega$ and the same
argument in the sectors of Sectors, Theorem 3. The Hamiltonian
$H$ and momentum $\mathbf P$ generate
$U(t,\mathbf x)=\exp(\mathrm i(tH-\mathbf x\cdot\mathbf P))$.
On $\mathcal D_\infty=\bigcap_{k\ge0}D(H^k)$ take $A$ in
$\mathcal P(B)$, the algebra generated by compact smooth
real-time smears in $B$ of the gauge-invariant local fields
of **all** dimensions. Let
$$
 B\subset\{(t,\mathbf x): |t|+|\mathbf x|<\varrho\},
 \qquad \int\eta=1,\qquad \operatorname{supp}\eta\subset[-\tau,\tau],
 \qquad \chi(\mathbf x)=1\quad(|\mathbf x|\le r),\qquad
 r>2\varrho+\tau ,
$$
with both cutoffs smooth and compactly supported. The
time variable is real also for complex tests. Write
$X=J_{4\alpha}(\eta\otimes\chi)$ for the localized component
of the supercurrent. For homogeneous operators the bracket
$[X,A\}$ is $XA-(-1)^{|X||A|}AX$ with $|\cdot|$ the parity.
All products below preserve the domain by Operators,
Theorems 2–4.

For the global supercharges $Q_\alpha,\overline Q_{\dot\alpha}$,
Operators (8) gives
$[\overline Q_{\dot\alpha},\varphi_V(h)\}
=\varphi_{\bar{\mathsf Q}_{\dot\alpha}V}(h)$
for a field of label $V$ and test $h$. The test does not
change. The graded product rule puts
$[\overline Q_{\dot\alpha},A\}$ in the **same** $\mathcal P(B)$.
Apply Operators (9) to both polynomials. One may first take
its prescribed spatial cutoff equal to one up to $r$.
The difference with $\chi$ has graded commutator zero with
both polynomials by locality, since
$r-\varrho>\tau+\varrho$. Thus
$$
 \begin{aligned}
 [\{\overline Q_{\dot\alpha},X\},A]
 &= [\overline Q_{\dot\alpha},[X,A\}\}
    +[X,[\overline Q_{\dot\alpha},A\}\}\\
 &= [\overline Q_{\dot\alpha},[Q_\alpha,A\}\}
    +[Q_\alpha,[\overline Q_{\dot\alpha},A\}\}\\
 &= [\{\overline Q_{\dot\alpha},Q_\alpha\},A] .
 \end{aligned} \tag{3}
$$
The plus sign in the first line uses the two odd entries.
Linearity handles a polynomial of mixed parity.

To evaluate the left side, the input to the field variation
is $J_{4\alpha}$ of dimension $7/2$. This is where the
low-dimensional comparison of Symmetry, Theorem 1 is used.
Algebra (17) transfers by that comparison and Operators (8).
The scalar in Symmetry (2) is zero by Theorem 2(a) there.
With the original positive coefficient $a$, spin matrices
$t^\nu_{\alpha\dot\alpha}$ of Cone (4) and orientation
$\varsigma$ this gives Stress (9) on the full domain,
$$
 \{\overline Q_{\dot\alpha},X\}
   =a\, t^\nu_{\alpha\dot\alpha}
    \big(\Theta+\tfrac12\mathcal C^1+
                    \tfrac{\varsigma}4\mathcal C^3\big)_{4\nu}
                  (\eta\otimes\chi) .
 \tag{4}
$$
Here $\Theta$ is the symmetric stress tensor. In the
improvements of Algebra (5) the components
$\mathcal C^1_{44},\mathcal C^1_{4k},\mathcal C^3_{4\nu}$
are respectively the negative spatial divergence of the
axial current, $\partial_k R_4$ and a spatial curl.
Their smears have derivatives on $\chi$ and commute with $A$.
In each sector the charges kill its vacuum and the axial
derivatives have zero mean, by Sectors, Theorems 3–4.
Equation (4) therefore also fixes the tensor mean to zero
there. It uses the original field identity, with no new
centering in the sector.

By Cone (22), (30) and Generation, Corollary 2 the right
side of (3) is $a\,t^\nu_{\alpha\dot\alpha}[G^{e_\nu},A]$
in the notation of Stress (5), with $G^{e_4}=-H$ and
$G^{e_k}=-\mathrm iP_k$ for spatial component $k$.
For independence of the four matrices multiply on the
right by $\mathsf S^T$ of Cone (6). The resulting matrices
are $1$ and $-\mathrm i\sigma_k$, with
$\sigma_j\sigma_k+\sigma_k\sigma_j=2\delta_{jk}1$
for the spatial Euclidean metric. Conjugation by a different
$\sigma_j$ gives $\operatorname{tr}\sigma_k=0$. Cyclicity gives
$\operatorname{tr}(\sigma_j\sigma_k)=2\delta_{jk}$. Taking the
trace and the three traces after multiplication by $\sigma_j$
in (3) thus separates all four components. Since $a>0$,
$$
 \begin{aligned}
 [\Theta_{44}(\eta\otimes\chi),A]&=-[H,A],&
 [\Theta_{4k}(\eta\otimes\chi),A]&=-\mathrm i[P_k,A],\\
 [T^{00}(\eta\otimes\chi),A]&=[H,A],&
 [T^{0k}(\eta\otimes\chi),A]&=[P_k,A] .
 \end{aligned} \tag{5}
$$
The second line uses $T^{00}=-\Theta_{44}$ and
$T^{0k}=\mathrm i\Theta_{4k}$ of Stress (2).
No convergence of a sequence of localized supercharges
on the vacuum entered (3).

**One null set.** In Sectors, Theorem 3 first impose the
identities on all components in a countable collection of
finite-dimensional field bases, a countable dense set
of tests on compact rational boxes, finite word lengths,
and rational strictly positive support margins. Use a
fixed unit-integral test plus a dense set of zero-integral
tests within each time interval. For the spatial cutoff a
fixed plateau suffices by the support argument above.
The decompositions can first be applied to bounded operators
after energy powers on the input by Operators (5), Cone (28)
and translation covariance. Thus equality on a countable
total family suffices. Iterating the energy bounds extends
each product on $\mathcal D_\infty$ and gives continuity
in the tests, with a finite number of extra graph powers
for that product. Every configuration with strict margins
is reached by this exhaustion. This gives a common
full-measure set for (3)–(5).

**The sign in the curl test.** Use Sector (4), (6) with the
metric $g$ of signature $+---$. Here $a$ denotes Sector's
translation vector, distinct from the scalar coefficient
in (4) above. The time step $\theta(t/R)$ is zero below
$-R$ and one above $R$. Write $L_R(a)$ for the integral
of the projected derivative tensor $D$ against the negative
cut-off test of Sector §2. By (6) there, integrating the
axial term by parts leaves the spatial boundary with the
exterior derivative of $w$ supported at $|t|\le R$.
The stress term uses $\partial^\gamma w^\beta T_{\beta\gamma}$.
Replacing $w$ by $a\theta(t/R)$ changes it by a derivative
of a compact-time test, hence only a spatial boundary by
stress conservation. The boundaries commute with $A$ for
$2R>2\varrho+R$. Use (5) with $\eta(t)=\theta'(t/R)/R$
and $\chi_R$ equal to one for $|\mathbf x|\le2R$.
Since $T_{k0}=-T^{0k}$, for **every** $R>2\varrho$,
$$
 [L_R(a),A]
   =a^\beta[T_{\beta0}(\eta\otimes\chi_R),A]
   =[a^0H-\mathbf a\cdot\mathbf P,A] .
 \tag{6}
$$
Thus the time vector gives $[H,A]$ and a positive spatial
coordinate vector gives $-[P_k,A]$ in (6). The charge
of $T^{0k}$ itself gives $+[P_k,A]$ in (5).
A tensor acting on just one independent factor could
not satisfy (6) for a time-dependent field of the other
factor. The scope here is the local polynomial algebra,
with no point-operator or local rotation assertion.

## 3. Order of quantifiers

For each $\delta$ outside the null set of §1 the selection
there gives a physical $\omega$ with zero vacuum energy
density and (2). In its decomposition with probability
measure $\mu$ the sector value $v$ of $\varphi$ satisfies
$v^2=\xi$ almost everywhere by Descent (5). Thus
$|v|^{-1}=\xi^{-1/2}$ is common. In fact each sign has
measure $1/2$ by Sectors, Theorem 4(c). This does not
count the sectors within a sign.

Use $d$ now for the **energy** in Uniform (1). Its proof
takes limits of these sectors at unchanged energies before
the shrinking-band argument. The estimate (6) there is
uniform on the common full-measure set. Hence its iteration
can start at a single energy $e>0$, giving $d=e/4$. This
$e$ is unrelated to the zero energy density. With
$\mathsf E$ the projection onto all invariant vectors,
$\Omega_\lambda$ the sector vacuum and $H_\lambda$ the
sector Hamiltonian, the conclusion is
$$
 \begin{gathered}
 \text{for almost every }\delta\in I'\quad
 \exists\ \text{a selection as in §1 and its }\omega
 \quad\exists\,d>0,\\
 1_{[0,d]}(H)=\mathsf E,\qquad
 1_{[0,d]}(H_\lambda)\mathcal H_\lambda
      =\mathbb C\Omega_\lambda\quad
          \text{for }\mu\text{-almost every }\lambda,\\
 \operatorname{supp}(H,\mathbf P)\setminus\{0\}
 \subseteq\{p:p^0\ge0,\ (p^0)^2-|\mathbf p|^2\ge d^2\}.
 \end{gathered} \tag{7}
$$
The last inclusion also holds in almost every sector
with this $d$, by disintegrating the spectral projections
of a countable base of open forbidden sets.
It is the additional argument in
[Uniform](overlap_gap_ward_uniform_dec27.md) and its
[review](overlap_gap_ward_uniform_review_dec27.md) that places
the existential energy quantifier before the sector quantifier.
A single-vacuum implication alone gives the reverse order.
No claim is made for every coupling, a unique selection,
a common lower bound in the coupling, or an arbitrary
modification of the fibers on a null set.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
