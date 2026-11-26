# Exact original orbit integration and the complete local source logarithm

26 November 2026 UTC. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `b08_new_scope` research agent.
Task `cliff40-15`, Issue [149], Wilson–Majorana route, toward frozen B08.
Current main: `d7bd2c16ec772371aa3fbef24efab61c61e97b0a`.
Parent science: PR166 at `ba1906d3a787dd9e1a6137e9a1fffe980f33e77b`.
Intended integration scope: `n1/research/cliff40_20261126/15/b08_alignment/`.

**Claim.** Integrating the existing independent nonroot forest Haar variables
before the fine Berezin integral gives an explicit local polynomial in all
twelve fine and twelve canonical source generators. Its exact logarithm has
the volume-independent local coefficient bound (11). Every mass and source
derivative, and the full original-source Ward insertion, is retained. This
does not supply the interacting bare trajectory required by B08.

This is the original forest / normalized 81-path first-block supplier.
It is not the different centered October block used in the separate
alignment calculation, and no quantitative estimate is transferred
between those two block maps here.

The physical input is the exact forest change, its independent normalized
Haar measures, and the source endpoint rotations in [compact sources],
sections 1–3, and [full quartic], equations (1)–(3). Both are pinned at
`dd8b8f0bfa02826bef7d94f874f9f5609e1be24b`. The source normalization and
hopping dictionary are fixed by [fine sources], equation (1), and
[fine block], equations (1)–(11). Exact local source copies and Git blob
hashes are recorded in `source_registry.json`.

## 1. Order of the existing finite integrations

Use `psi` for the transported fine spinor in the existing forest frame.
The original spinor at a nonroot vertex is

\[
 \psi_{\mathrm{original},a}(x)
       =\operatorname{Ad}(\Omega_x)\psi_a(x),\qquad a=1,2,3,4.
 \tag{1}
\]

The index `a` remains the full spinor index. Each vector in (1) has the
three adjoint color entries. The scalar action, physical normalized
blocking kernels, and transported fine fermion action are independent
of the 80 nonroot orbit variables in each cell. Their original measures
are the product of normalized `SU(2)` Haar measures. The Berezin change
has Jacobian one because the adjoint matrix has determinant one in each
of the four spinor copies. All source couplings at roots remain their
original fixed-frame couplings.

Consequently the exact replacement inside the full unnormalized block
integrand is

\[
 \int\!\prod_{x\ \mathrm{nonroot}}dH(\Omega_x)
    \exp\!\left[\sum_{x\ \mathrm{nonroot}}
           \eta_x^T\operatorname{Ad}(\Omega_x)\psi_x\right]
 =\prod_{x\ \mathrm{nonroot}}
     \int dH(\Omega_x)
       e^{\eta_x^T\operatorname{Ad}(\Omega_x)\psi_x}.
 \tag{2}
\]

This is coefficientwise Fubini in a finite exterior algebra. It commutes
with the original fine Berezin integration. Thus the physical kernel

\[
 \frac{1}{\operatorname{Pf}(3C_{\mathrm{coarse}})}
 \exp\!\left[-\frac32
       (\chi-Q\psi/\sqrt3)^TC(\chi-Q\psi/\sqrt3)\right]
 \tag{3}
\]

and the measure `d psi/Pf C_fine` are retained literally. With `d_C chi`
the scalar factor is still `3^(-6 V_c)`. Every gauge-kernel denominator
also stays in its original scalar integral. At zero source every factor
on the right of (2) equals one. The resulting source polynomial still
undergoes the full fine and retained Berezin integrals, with the physical
signed normalization of the source proof.

## 2. Complete invariant polynomial, with the spinor indices retained

In this section all variables are at one existing nonroot site. The dot,
cross product, and oriented trilinear form `epsilon` are the usual
bilinear Euclidean color contraction and volume form, extended in the
written order to Grassmann coefficients. In particular an odd color
vector can have a nonzero cross product with itself.

For each of the four spinor indices, exterior multiplication gives

\[
\begin{split}
 e^{\eta_a^T\operatorname{Ad}(\Omega)\psi_a}
 ={}&1+\eta_a^T\operatorname{Ad}(\Omega)\psi_a\\
 &-\frac14(\eta_a\mathbin{\times}\eta_a)^T
         \operatorname{Ad}(\Omega)
                  (\psi_a\mathbin{\times}\psi_a)\\
 &-\frac1{36}\epsilon(\eta_a,\eta_a,\eta_a)
                    \epsilon(\psi_a,\psi_a,\psi_a).
\end{split}
 \tag{4}
\]

Indeed the exponential terminates at the third power for each fixed
spinor index. The quadratic coefficient is the negative matrix of
second minors; the cofactor identity for an oriented orthogonal matrix
reduces it to the second line of (4). The third coefficient is minus its
determinant, which equals one. The factors `1/4` and `1/36` account for
the two and six occurrences in the two alternating color tensors.
Equation (4) is an exact identity with every local generator present.

The product of (4) over all four spinor indices is of degree at most
four in the adjoint matrix. Thus the complete original Haar integral
requires only the following five tensor moments. Here `delta` is the
color inner product tensor. For four slots, `delta_pi` is the product
of two such tensors for one of the three pairings
`(12)(34)`, `(13)(24)`, `(14)(23)`:

\[
\begin{array}{c|c}
 j &\displaystyle\int dH(\Omega)\,
                       \operatorname{Ad}(\Omega)^{\otimes j}\\ \hline
 0&1\\
 1&0\\
 2&\dfrac13\,\delta\otimes\delta\\
 3&\dfrac16\,\epsilon\otimes\epsilon\\
 4&\dfrac1{30}\left[
       4\sum_\pi\delta_\pi\otimes\delta_\pi
        -\sum_{\pi\ne\sigma}\delta_\pi\otimes\delta_\sigma
                    \right].
\end{array}
 \tag{5}
\]

For clarity, (4)–(5) give the following closed polynomial with no
undetermined Haar moment. The colon contracts the full color row and
column tensor slots, in increasing spinor order; multiplication of its
Grassmann coefficients keeps that order:

\[
\begin{split}
 &\int dH(\Omega)\,e^{\sum_{a=1}^4
                       \eta_a^T\operatorname{Ad}(\Omega)\psi_a}\\
 &=\sum_{I\subseteq\{1,2,3,4\}}
 \prod_{a\notin I}\left[
       1-\frac{\epsilon(\eta_a,\eta_a,\eta_a)
                  \epsilon(\psi_a,\psi_a,\psi_a)}{36}\right]\\
 &\quad\times
 \left[\bigotimes_{a\in I}
       \left(\eta_a\otimes\psi_a
          -\frac{(\eta_a\times\eta_a)\otimes
                   (\psi_a\times\psi_a)}4\right)\right]
 :\begin{cases}
      1,&|I|=0,\\
      0,&|I|=1,\\
      (\delta\otimes\delta)/3,&|I|=2,\\
      (\epsilon\otimes\epsilon)/6,&|I|=3,\\
      \left(4\sum_\pi\delta_\pi\otimes\delta_\pi
             -\sum_{\pi\ne\sigma}
                       \delta_\pi\otimes\delta_\sigma\right)/30,
                          &|I|=4.
    \end{cases}
\end{split}
 \tag{6}
\]

To prove (5), invariance gives the displayed invariant tensors. At
order two, orthogonality fixes the coefficient `1/3`; at order three,
the determinant fixes `1/6`. The three order-four pair tensors have
Gram matrix with diagonal 9 and off-diagonal 3. Contracting the
fourth moment with any one of these invariant tensors must return
that same tensor. The inverse of this Gram matrix has diagonal
`2/15` and off-diagonal `-1/30`, giving the last line of (5).

An independent exact evaluation used in the checker represents `SU(2)`
by the uniform unit sphere in four real quaternion coordinates. The
normalized sphere moment of powers `2r_0,...,2r_3` equals

\[
 \int_{S^3}\prod_{j=0}^3 q_j^{2r_j}\,dH(q)
 =\frac{\prod_{j=0}^3(2r_j)!}
        {4^{\sum_jr_j}\prod_{j=0}^3r_j!\,(\sum_jr_j+1)!};
 \qquad
 \int_{S^3}q_0^{n_0}\cdots q_3^{n_3}\,dH(q)=0
 \quad\text{if any }n_j\text{ is odd}.
 \tag{7}
\]

Separate the radial integral in the product of four Gaussian integrals
to obtain (7). Each adjoint entry is quadratic in these coordinates.
The checker compares all 715 unordered entry products through degree
four, and all 7,381 ordered products, with (5).

## 3. Exact complete norms and positive fixed source radius

Use the canonical absolute exterior coefficient norm of [compact
sources], section 3. Give every fine generator radius two, and every
canonical source generator the same positive radius `r_eta`. The
subscript `2,r_eta` below records these two radii. All twelve variables
of each type are counted.

In the canonical ordering with the source generators before the fine
generators, (6) has exactly 10,240 nonzero monomials. Each monomial has
the same source and fine degree. Its complete absolute norm is

\[
\begin{split}
 \left\|\int dH(\Omega)e^{\eta^T\operatorname{Ad}(\Omega)\psi}
                      \right\|_{2,r_\eta}
 ={}&1+18(2r_\eta)^2+64(2r_\eta)^3
          +\frac{603}{5}(2r_\eta)^4
          +\frac{1152}{5}(2r_\eta)^5\\
 &+\frac{1548}{5}(2r_\eta)^6
          +\frac{1152}{5}(2r_\eta)^7
          +\frac{603}{5}(2r_\eta)^8\\
 &+64(2r_\eta)^9+18(2r_\eta)^{10}+(2r_\eta)^{12}.
\end{split}
 \tag{8}
\]

All degrees in (8) come from the finite product (6), not from an
infinite series estimate. The corresponding counts by source degree
are shown alongside the exact logarithm coefficients below. The
constant coefficient is one and the source degree is at least two
away from that constant. Therefore its logarithm is the complete
finite sum

\[
 \log\!\int dH(\Omega)e^{\eta^T\operatorname{Ad}(\Omega)\psi}
 =\sum_{j=1}^{6}\frac{(-1)^{j+1}}{j}
       \left[\int dH(\Omega)e^{\eta^T\operatorname{Ad}(\Omega)\psi}
                                     -1\right]^j.
 \tag{9}
\]

| Source degree | Nonzero integral monomials | Sum of absolute logarithm coefficients |
|---:|---:|---:|
| 0 | 1 | 0 |
| 1 | 0 | 0 |
| 2 | 54 | 18 |
| 3 | 256 | 64 |
| 4 | 927 | 228/5 |
| 5 | 2304 | 768/5 |
| 6 | 3156 | 2038/5 |
| 7 | 2304 | 128 |
| 8 | 927 | 9511/25 |
| 9 | 256 | 640 |
| 10 | 54 | 100/3 |
| 11 | 0 | 0 |
| 12 | 1 | 20096/135 |

Multiplying each entry in the last column by `(2 r_eta)^degree` and
adding gives the exact full logarithm norm. The logarithm has exactly
10,239 nonzero monomials, with the same positive-degree support counts
as the integral. At the explicit fixed positive radius `r_eta=1/24`,

\[
\begin{aligned}
 \left\|\int dH(\Omega)e^{\eta^T\operatorname{Ad}(\Omega)\psi}
                                  -1\right\|_{2,1/24}
       &=\frac{7529171725733}{44580502241280}<\frac14,\\
 \left\|\log\!\int dH(\Omega)e^{\eta^T\operatorname{Ad}(\Omega)\psi}
                                    \right\|_{2,1/24}
       &=\frac{15515585509783}{94036996915200}<\frac16.
\end{aligned}
 \tag{10}
\]

Every positive degree in (9) is at least two. For `0<r_eta<=1/24`,
rescaling its complete coefficient norm therefore proves

\[
 \boxed{
 \left\|\log\!\int dH(\Omega)
                  e^{\eta_x^T\operatorname{Ad}(\Omega)\psi_x}
                                    \right\|_{2,r_\eta}
    <96r_\eta^2.}
 \tag{11}
\]

Each logarithm in (11) is supported at its original fine vertex `x`
and is independent of the transported gauge links. Thus a rooted
support weight `e^(a |Y|)` costs exactly `e^a`, for every `a>0`;
all nonzero link derivatives of this local source vertex vanish.
At roots the original fixed-frame logarithm is `eta_x^T psi_x`, of
norm `24 r_eta`. A separately fixed root rotation gives the bound
`24 sqrt(3) r_eta` instead. This yields a complete local source
logarithm at every vertex with a positive radius independent of
volume and coupling. Smaller positive source radii make its rooted
norm arbitrarily small.

For an analytic check of finiteness not using the exact table, the
sum of absolute entries of a real adjoint rotation is at most
`3 sqrt(3)`. The complete original exponent has norm at most
`24 sqrt(3) r_eta`. Its Haar average loses its degree-one term, so
the norm of the difference from one is at most
`sum_{n=2}^{12}(24 sqrt(3) r_eta)^n/n!`. At
`r_eta<=1/(48 sqrt(3))`, this is less than `1/4`, and (9) has
norm less than `1/3`. The stronger explicit radius and constant
in (10) follow from the exact finite coefficients in (6).

## 4. Every source derivative and the mass dictionary

Left exterior differentiation and coefficientwise Haar integration
commute. For any ordered list of distinct canonical source generators
and fine generators, with respectively `k` and `l` entries, the complete
derivative norm of (9) is bounded by

\[
 \frac{1}{r_\eta^k2^l}
 \left\|\log\!\int dH(\Omega)
                   e^{\eta^T\operatorname{Ad}(\Omega)\psi}
                                    \right\|_{2,r_\eta}
 <\frac{96r_\eta^{2-k}}{2^l}.
 \tag{12}
\]

This follows monomial by monomial: each chosen generator is either
absent, giving zero, or removed once. Repetition of a generator in the
derivative list gives zero. The statement includes the complete 24
generator algebra and every allowed derivative order.

At fixed canonical sources and transported fine fields, the Haar
polynomial and its logarithm are independent of the bare mass `m`:

\[
 \partial_m^n\int dH(\Omega)
                     e^{\eta^T\operatorname{Ad}(\Omega)\psi}=0,
 \qquad
 \partial_m^n\log\!\int dH(\Omega)
                     e^{\eta^T\operatorname{Ad}(\Omega)\psi}=0
 \quad(n\ge1).
 \tag{13}
\]

The physical hopping source requires its original dictionary. By
[fine block], `2 kappa=1/(m+4)` and
`psi=sqrt(2 kappa) chi_hop`. Therefore

\[
 \eta=\sqrt{m+4}\,\eta_{\mathrm{hop}}.
 \tag{14}
\]

Every term of source degree `n` in (6) or (9) acquires the factor
`(m+4)^(n/2)`. Its exact derivative of every order `j` is

\[
 \partial_m^j(m+4)^{n/2}
 =\left[\prod_{i=0}^{j-1}\left(\frac n2-i\right)\right]
                   (m+4)^{n/2-j}.
 \tag{15}
\]

The empty product equals one. Equation (15), together with the full
degree table, retains every mass mark from (14). Throughout
`|m|<=1/2592`, the fixed positive hopping-source radius
`sqrt(2592)/(24 sqrt(10369))` places all substituted canonical sources
inside (10). The source-free hopping normalization `(2 kappa)^(6V)`
remains the separate exact factor of the physical dictionary.

Every specified source-row family independent of the orbit variables
may be substituted into the canonical `eta` after (6), equivalently
before the original Haar integral. Its quantitative locality uses that
family's actual row, column, and support bounds, as required by
[compact sources]. A source row or marked observable that depends on
the orbit variables instead stays inside the same original Haar
integral as an insertion. In that case substitution after averaging is
not asserted. Its complete marked integral is retained coefficientwise,
as in (17), and estimated using its actual supremum coefficient norm
and the full exponential factor in (18).

## 5. The complete odd source Ward mark

Use the original odd variation `Q_xi` with its commuting full spinor
parameter. The source exponent is even. Graded differentiation gives
the exact identity

\[
\begin{split}
 Q_\xi\bigl(\eta^T\operatorname{Ad}(\Omega)\psi\bigr)
 ={}&(Q_\xi\eta)^T\operatorname{Ad}(\Omega)\psi\\
    &-\eta^T\bigl(Q_\xi\operatorname{Ad}(\Omega)\bigr)\psi
     -\eta^T\operatorname{Ad}(\Omega)(Q_\xi\psi).
\end{split}
 \tag{16}
\]

In particular the varying forest frame in the second line is retained.
If the canonical sources are inert, only the first line vanishes.
The correct averaged source insertion is the full expression

\[
 \int dH(\Omega)
    \left[Q_\xi\bigl(\eta^T\operatorname{Ad}(\Omega)\psi\bigr)\right]
                  e^{\eta^T\operatorname{Ad}(\Omega)\psi}.
 \tag{17}
\]

For derivations acting on `eta` and `psi` with orbit-independent
coefficients and fixing `Omega`, this is exactly the corresponding
derivative of (6), and multiplying by the algebraic inverse of (6)
gives the derivative of (9). For the actual induced
forest variation with orbit-dependent coefficients, (17) itself is
the identity to use. Neither a forest-frame term nor a derivative of
the original action, kernel, measure, or normalized law is inferred
to vanish from (13).

The integral in (6) has scalar coefficient one. Its inverse is the
finite geometric sum through the sixth power of its difference from
one. Hence on the radius in (10) its full norm is at most `4/3`.
The complete source insertion divided by that local unit obeys

\[
\begin{split}
 &\left\|
  \left[\int dH(\Omega)e^{\eta^T\operatorname{Ad}(\Omega)\psi}\right]^{-1}
   \int dH(\Omega)
    \left[Q_\xi\bigl(\eta^T\operatorname{Ad}(\Omega)\psi\bigr)\right]
                    e^{\eta^T\operatorname{Ad}(\Omega)\psi}
                                  \right\|_{2,r_\eta}\\
 &\quad\le\frac43
    \left[\sum_{n=0}^{12}\frac{(24\sqrt3r_\eta)^n}{n!}\right]
    \sup_\Omega
      \left\|Q_\xi\bigl(\eta^T\operatorname{Ad}(\Omega)\psi\bigr)
                                  \right\|_{2,r_\eta}.
\end{split}
 \tag{18}
\]

All norms here include any additional marked generators. In the
canonical color coefficient norm, the final factor is at most

\[
 2\sqrt3\sum_{a=1}^4\|Q_\xi\eta_a\|_{\ell^1}
 +8r_\eta\|Q_\xi\operatorname{Ad}(\Omega)\|_{\mathrm{entry}\,\ell^1}
 +\sqrt3r_\eta\sum_{a=1}^4\|Q_\xi\psi_a\|_{\ell^1}.
 \tag{19}
\]

The first and third sums include all three color entries for each
retained spinor index, and the middle norm includes all nine matrix
entries. These are norm definitions, with the physical spinor tensors
in (16)–(17) kept intact. Equation (19) follows from the row and column
absolute sums of an orthogonal matrix, each at most `sqrt(3)`.

Equations (16)–(19) supply an exact marked-source interface. Bounds
for the actual varying forest frame and actual induced variation
remain the responsibility of the full Ward supplier. All mass or
further source marks may be applied coefficientwise to (16)–(18),
with the usual complete Leibniz rule and, for hopping sources,
the exact factors in (15).

## 6. Consequence for the ongoing B08 attempt

The original orbit-source non-Gaussian terms are represented as
strictly local, complete, small positive-radius vertices before
fermion integration. This is compatible with arbitrary spatial
weights at this stage and requires no decreasing exponent as the
source degree increases. Some of these coefficients are nonzero at
zero gauge fluctuation; for example the full fixed-spinor cubic
term in (4) survives the Haar integral with coefficient `-1` in
the canonically ordered top color monomial. Its price is paid by
the fixed source radius, with no claim of a factor `g^2`.

The remaining fine Berezin and transported compact integrals still
generate their connected interaction and normalization. The present
identity does not bound all later interacting conditional laws,
provide the complete physical Ward slope, or keep an actual tuned
bare trajectory inside all required later source domains. Those are
the B08 supplier obligations recorded on Issue [104]. The accepted
score and frozen acceptance statement are unchanged.

## 7. Reproducible finite scope

`verify_exact_original_haar_sources.py --write` writes the deterministic
certificate; `--check` recomputes it and requires exact byte agreement.
The checker uses exact integer and rational arithmetic, the full four
spinor copies and all 24 local generators. It checks quaternion
orthogonality and cofactor identities, all Haar moments in (5), the
complete coefficient algebra in (6)–(9), the norm fractions in (10),
and independent color-rotation Ward identities. Its negative controls
detect loss of the oriented cubic term and loss of an original source
coefficient. The exact finite algebra supports this local statement;
the volume-independent local support and finite Fubini argument are
proved above. No finite computation is called a proof of the missing
multiscale interacting trajectory.

[149]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/149
[104]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/104
[compact sources]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dd8b8f0bfa02826bef7d94f874f9f5609e1be24b/n1/research/stage40_followup_20261124/compact/global_compact_sources_and_surgery.md
[full quartic]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dd8b8f0bfa02826bef7d94f874f9f5609e1be24b/n1/research/stage40_followup_20261124/quartic/complete_compact_quartic.md
[fine sources]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dd8b8f0bfa02826bef7d94f874f9f5609e1be24b/n1/research/stage30_20261124/wilson/fine/source_module.md
[fine block]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dd8b8f0bfa02826bef7d94f874f9f5609e1be24b/n1/research/stage30_20261124/wilson/fine/gap_and_locality.md
