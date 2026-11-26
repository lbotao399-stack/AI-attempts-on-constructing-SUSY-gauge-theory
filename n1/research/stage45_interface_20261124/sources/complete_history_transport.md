# Complete blocking histories, source contacts and the physical-word condition

**24 November 2026. Human operator: Li Botao. Author: ChatGPT, GPT-6
Astra Pro, operator-extraction agent.**

Task stage45-complete-interface-20261124, [Issue 74](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/74),
bounded child of Issue 72. Wilson–Majorana C14 interface.
Input a573a6a4aab8412655530317e6e4fae2dac7e617.

This note extends the polynomial-witness result to the exact complete
history and writes every simultaneous retained-source contact. The
physical-word inequality in section 5 is a sufficient condition based
on the already proved thermal transfer theorem. Uniform membership of
the actual signed critical output in that condition is not proved.

## 1. The actual positive auxiliary law and every Majorana field

Use the complete normalized averaged gauge kernels of
[exact reference transport](../../stage35_followup_20261124/kernel_normalization/exact_reference_transport.md).
At a finite depth \(J\), the original gauge field is \(U_0\);
\(U_1,\ldots,U_J\) are the actual successive retained gauge fields.
All independent forest Haar variables are included in the same
integrals. The scalar measure before the fermion integration is
\[
 dU_0\,e^{-S_W(U_0)/g^2}
       \prod_{j=0}^{J-1}
          \bigl[dU_{j+1}\,K_j(U_{j+1}\mid U_j)\bigr],
 \qquad
 \int dU_{j+1}\,K_j(U_{j+1}\mid U_j)=1 .
 \tag{1}
\]
Each complete kernel in (1) includes its positive normalization
denominator, including at vanishing path average. It is not replaced
by a product-Haar law on a conditional fine fiber.

For the Majorana variables use
\(\chi_0=\lambda,\chi_1,\ldots,\chi_J\) and the normalized kernels of
[exact blocking, equations (3)–(4)](../../stage30_20261124/wilson/exact_blocking.md).
In this note \(Q_j\) is the **one-step** coisometry from level \(j\)
to level \(j+1\), as in the exact tagged-history theorem. Its ordered
product \(Q_{j-1}\cdots Q_0\) is the \(Q_b\) of the repeated kernel,
where \(b=3^j\). This spells out the existing two uses of \(Q\).
The kernels obey, as identities in every incoming Majorana field,
\[
 \int d_C\chi_{j+1}\,
 K(\chi_{j+1},\chi_j;U_j,U_{j+1})=1 .
 \tag{2}
\]
All original sources are inserted before (2). Sources for any
retained levels can be inserted before those levels are integrated.
The result is one complete finite polynomial in the original and
retained external tags. There is no division by an uncompensated
physical Pfaffian.

The gauge kernels are fermion independent. Finite Berezin integration
and compact Fubini therefore prove
\[
 [1]P_m(U_0,\ldots,U_J;\hbox{all sources})
       =\frac{\operatorname{Pf}(CD_W(m;U_0))}
                     {\operatorname{Pf}(C)}
 \tag{3}
\]
after **every** Majorana field in this displayed history has been
integrated. This holds pointwise in the entire gauge history, before
any auxiliary gauge integration. It also holds if the exact reference
is reorganized with a stabilizing curvature term and its opposite
interaction: those terms cancel in the unchanged complete integrand.

## 2. Polynomial duality survives every complete history

All fixed-path coisometries and their finite products are polynomial
in the real link coordinates. Every complete source coefficient
before the gauge integrations is therefore polynomial in the entire
history. The nonpolynomial positive gauge-kernel normalizers remain
in (1), where the proof of
[polynomial duality](polynomial_spectator_duality.md) uses only their
positivity and finite total integral.

In particular the polynomial witness for (3) depends only on \(U_0\).
Integrating (1) over the auxiliary fields gives exactly
\[
 \boxed{\begin{split}
 &\sup_{\substack{A(U_0)\ {\rm invariant\ polynomial}\\
                             \sup|A|\le1}}
 \left|\frac1{Z_m}\int (1)\,A(U_0)\,[1]P_m\right|
                 =\frac{Z_{\rm abs}(m)}{Z_m},\\
 &\frac1{Z_m}\int (1)\,
       \|P_m(U_0,\ldots,U_J;\hbox{all sources})\|_\rho
                 \ge\frac{Z_{\rm abs}(m)}{Z_m}.
 \end{split}}
 \tag{4}
\]
Here \(\int(1)\) means integration against the full measure displayed
in (1); it is used to avoid hiding any of its factors. The complete
coefficientwise duality and explicit error of the companion apply
with that same measure. Each spectator may depend on the whole
history, while the empty-coefficient witnesses need only \(U_0\).

This statement must be distinguished from integrating away the
original gauge history **before** taking an absolute value. A signed
coarse marginal can have smaller total variation, by the triangle
inequality. Equation (4) does not identify the total variation of
that smaller marginal with \(Z_{\rm abs}/Z_m\).
What survives exactly is the decorated original observable: insert
each \(A_n(U_0)\) before blocking, carry its complete density through
the kernels, and its numerator remains unchanged. Any claimed norm
controlling all such original bounded polynomial spectators must
therefore still control the first line of (4).

An exact compact change of gauge variables preserves the same
integrals, with its full Haar Jacobian. The transported witness need
not remain polynomial in those new coordinates; it remains the
same original polynomial observable pulled back by the exact map.

## 3. Every simultaneous cross-level contact

The formal normalized Gaussian noises are
\[
 \zeta_j=\chi_j-3^{-j/2}Q_{j-1}\cdots Q_0\lambda
                  \qquad (j\ge1).
 \tag{5}
\]
This is a Grassmann Gaussian identity, not a positive random-variable
interpretation. Each one-step independent increment has covariance
\(C^{-1}/3\). The coisometry identity
\(Q_jC^{-1}Q_j^T=C^{-1}\) yields
\[
 \begin{split}
 \mathbb E\,\zeta_j\zeta_j^T
       &=c_{3^j}C^{-1},
        &c_{3^j}&=\frac{1-3^{-j}}2,\\
 \mathbb E\,\zeta_j\zeta_k^T
       &=c_{3^j}\,3^{-(k-j)/2}
          C^{-1}(Q_{k-1}\cdots Q_j)^T
        &&(j<k),\\
 \mathbb E\,\zeta_k\zeta_j^T
       &=-\bigl(\mathbb E\,\zeta_j\zeta_k^T\bigr)^T
        &&(j<k).
 \end{split}
 \tag{6}
\]
Indeed \(\zeta_{j+1}=3^{-1/2}Q_j\zeta_j\) plus the next independent
increment. Its diagonal covariance obeys
\(c_{3^{j+1}}=(1+c_{3^j})/3\), with \(c_1=0\).
Iterating the same recursion from level \(j\) to \(k\) proves the
second line. This retains every cross-level contact.

Let \(a\) be the original lattice spacing. Give the retained field at
level \(j\) its physical factor
\(R_j^{-3/2}\), where \(R_j=3^ja\), and denote its source by
\(\eta_j\). The original fine source is \(\eta_0^TF\lambda\).
The exact conditional source polynomial is
\[
 \begin{split}
 &\int\prod_{j=1}^{J}d_C\chi_j\,
       \prod_{j=0}^{J-1}K(\chi_{j+1},\chi_j)
       \exp\!\left[\eta_0^TF\lambda+
                    \sum_{j=1}^{J}\eta_j^TR_j^{-3/2}\chi_j\right]\\
 &=\exp\!\left[-\frac12
       \sum_{j,k=1}^{J}\eta_j^TR_j^{-3/2}
           \bigl(\mathbb E\,\zeta_j\zeta_k^T\bigr)
                      R_k^{-3/2}\eta_k\right]\\
 &\qquad\cdot
   \exp\!\left[\eta_0^TF\lambda+
       \sum_{j=1}^{J}\eta_j^T
              R_j^{-3/2}3^{-j/2}Q_{j-1}\cdots Q_0\lambda\right].
 \end{split}
 \tag{7}
\]
The negative sign in the first exponential is the original
left-source convention. Both exponentials terminate in the full
external-source algebra. Equation (7) is valid before the physical
Majorana integral and at singular \(D_W(m)\).

Multiplying (7) by the exponential with the opposite complete
contact quadratic recovers the simultaneous physical mean-source
polynomial. Every coefficient is retained in both directions.
For a complete coefficient norm, either multiplication costs at
most the exponential of the norm of the full quadratic in (7).
The empty coefficient of both contact factors is exactly one.
Thus contact removal cannot change (3) or (4).

## 4. Explicit contact budget for a fixed final physical scale

For original sources together with all sources on the final retained
field, (7) reduces to the existing exact dictionary
\[
 \exp\!\left[-\frac{1-b^{-1}}{4R^3}\eta^TC^{-1}\eta\right]
                   P_m^{\rm mean}(U_0,\ldots,U_J;\eta_0,\eta),
 \quad b=3^J,\quad R=ab.
 \tag{8}
\]
The mean row is exactly \(R^{-3/2}b^{-1/2}Q_b\); there is no
renormalization of the original source convention.

In the canonical coefficient companion norm, give the twelve source
coordinates at a final site \(x\) a common radius \(\rho_x\).
The pinned charge matrix has six unit canonical pair coefficients
at that site. Hence the complete contact polynomial and its inverse
have the same exact norm
\[
 \boxed{\displaystyle
 \prod_{x\ {\rm at\ the\ final\ scale}}
       \left(1+\frac{1-b^{-1}}{2R^3}\rho_x^2\right)^6
 \le
 \exp\!\left[\frac{3}{R^3}
                    \sum_x\rho_x^2\right].}
 \tag{9}
\]
The factor six counts all four spinors and all three colors.
Equation (9) is independent of depth at a fixed physical \(R\) and
a fixed summable final source-radius budget. It does not claim a
uniform bound after choosing arbitrarily many sources with fixed
nonzero radii in growing physical volume.

For a simultaneous list at multiple levels, the full matrix (6),
including its off-diagonal blocks and actual transports, must be
used in (7). Applying (9) independently at each level would miss
the cross contacts and is not the stated result.

## 5. A sufficient condition in the same physical thermal trace

The [physical-resolution transfer theorem](../../stage35_20261124/sources/physical_resolution_transfer_bound.md),
especially its sections 2–4, already proves the required complete
slice-source operator map and thermal trace inequality on
\(|m|\le1/2592\). That result is imported here, not claimed anew.
Coincident source fields at one slice are mapped as their **entire
ordered polynomial**. Multiplying their separately mapped operators
would omit its finite contact terms.

First integrate the actual auxiliary gauge kernels in (1) in the
observable, preserving every original fermion variable. For a
specified complete source polynomial with its spectator, suppose
this pullback has an exact decomposition into time-ordered words
\[
 \sum_\alpha c_\alpha(\eta)
       \prod_q^{\rm time\ order}
                  {\cal O}_{\alpha,q}(U_{t_q},\lambda_{t_q}).
 \tag{10}
\]
Here \(c_\alpha\) are scalar external-source polynomials, and each
\({\cal O}_{\alpha,q}\) is a full slice polynomial whose exact
transfer insertion \(\widehat{\cal O}_{\alpha,q}\) is a bounded
operator on the same physical Hilbert space as \(Z_m\).
Equal times are combined into one full polynomial before applying
that insertion map. This is a representation of the actual
observable, not an equality defined only after taking its
expectation. Finite sums suffice. Infinite sums require both
coefficientwise validity of the original pullback and the absolute
cost convergence below.

Its existing projective physical-word cost is bounded by
\[
 \sum_\alpha\|c_\alpha\|_\rho
                   \prod_q\|\widehat{\cal O}_{\alpha,q}\|.
 \tag{11}
\]
The infimum over such representations is the projective norm
already described in section 4 of the imported theorem. Applying
its same-physical-trace inequality term by term proves
\[
 \boxed{\displaystyle
 \|\hbox{complete normalized physical source polynomial}\|_\rho
 \le
 \sum_\alpha\|c_\alpha\|_\rho
                   \prod_q\|\widehat{\cal O}_{\alpha,q}\|.}
 \tag{12}
\]
For final retained sources, (9) supplies the explicit additional
contact multiplier when (10) represents the physical mean polynomial.
Original fine sources remain among the \(\eta\)'s in (10)–(12).

The distinction from (4) is essential: (12) takes each full physical
signed expectation before its exterior coefficient norm. It does
not move the absolute value inside the original gauge integral.
Uniform control of (11) for all sup-bounded polynomial spectators
would, by (4), itself imply the missing average-sign bound.

There is a precise charged-word alternative. Suppose a word in (10)
has genuine bounded intertwiners between specified static-charge
Hilbert spaces, with positive temporal intervals \(n_q\) summing to
\(N_t\). Zero intervals are combined with the coincident insertion.
Rectangular trace Hölder gives the sufficient weighted cost
\[
 \sum_\alpha\|c_\alpha\|_\rho
   \prod_q\|\widehat{\cal O}_{\alpha,q}\|
   \prod_q
      \left(\frac{Z_{{\rm sector}(\alpha,q)}(m)}{Z_m}\right)^{n_q/N_t}.
 \tag{13}
\]
This retains the actual sector denominators. On \(m=-\delta\),
\(0\le\delta\le1/2592\), the proved
[signed comparison, equation (7)](../../stage35_followup_20261124/sources/signed_mass_transfer_boundary.md)
and [mixed-word theorem](../../stage35_followup_20261124/sources/static_charge_partition_bound.md)
bound (13) by the following expression, where
\(V=V_sN_t\) is the original four-dimensional site count and \(V_s\)
is its spatial site count:
\[
 (1-\delta)^{-6V}
   \sum_\alpha\|c_\alpha\|_\rho
     \prod_q\|\widehat{\cal O}_{\alpha,q}\|
     \prod_q d_{\alpha,q}^{\,n_q/N_t},
 \tag{14}
\]
where \(d_{\alpha,q}\) is the dimension of the actual external
representation on that interval. For at most \(r\) adjoint charges
at any time the last product is at most \(3^r\).
The volume factor in (14) is retained. The fact that its upper
envelope diverges in a given limit is not a proof that the actual
sector ratio diverges.

## 6. What the current complete path bounds do and do not supply

The admitted compact component has strong, individual row/column/root
coefficient envelopes for its gapped reference inverse and source
shift; see
[strong inverse envelopes](../../stage40_connected_20261124/extraction/strong_compact_inverse_envelopes.md)
and [all-depth guarded sources](../../stage40_connected_20261124/extraction/all_depth_guarded_majorana_sources.md).
Their actual long words, full Majorana blocks and supports are
retained. These are estimates before the physical signed
normalization. They are not estimates of (11) or (13).

There is a useful exact normalization check on the physical mean row.
Each original site in a \(b^4\)-site physical block occurs once in
\(Q_b\), with coefficient \(b^{-2}\) multiplying a full orthogonal
adjoint transport and the spin identity. Therefore its sum of
individual endpoint **block operator norms** is exactly
\[
 \boxed{\displaystyle
 \sum_{x\ {\rm in\ the\ block}}
       \bigl\|R^{-3/2}b^{-1/2}Q_b|_x\bigr\|
       =R^{-3/2}b^{3/2}=a^{-3/2}.}
 \tag{15}
\]
Any corresponding sum over all scalar entries is at least this
block-norm sum. Using an entrywise triangle inequality alone at
fixed physical \(R\) therefore does not provide a uniform bound
for these rows. Shrinking the external source radii to absorb
(15) changes the physical source seminorm and must be stated.

The slice-local theorem instead uses its proved coherent spatial
square-sum and the time integral. Applying that rule to the actual
nested multi-time transports requires a physical-word
representation with the actual operator costs, not just orthogonality
at each fixed gauge history. The
[hierarchical majorant obstruction](../../stage35_20261124/sources/hierarchical_majorant_obstruction.md)
and the signed comparison already identify this missing step.
The normalized auxiliary gauge kernels also depend on the history:
their positivity alone does not make their pullback a contraction
of the projective physical-word norm (11).

Thus (7), (9), (12) and (13) specify a constructive sufficient route:
retain the exact mean/contact pullback, exhibit its time-word
representation, and bound its complete weighted cost on the actual
mass trajectory. No uniform cost for the current admitted compact
output or its subsequent physical hierarchy has been established
here. C14 and C15 receive no completion credit from this dictionary.

## 7. Exact finite certificate

[verify_polynomial_source_interface.py](verify_polynomial_source_interface.py)
integrates every variable in a twelve-coordinate Majorana control
with two retained copies and all 36 source tags. It compares direct
Berezin integration with the complete mean/cross-contact formula.
The tensor-factor certificate covers all \(2^{36}\) source subsets
by exact identities on every factor, including the identically zero
ones; the program does not claim to enumerate \(2^{36}\) coefficients
individually. Signed and zero scalar controls are included.

The composed contacts in the rational control use two depth-two
kernel blocks, each with mean factor \(1/3\) and contact \(4/9\).
The final mean factor is \(1/9\), its contact is \(40/81\), and the
cross contact is \(4/27\). These are exactly (6). The control verifies
the complete finite Gaussian algebra, not the physical lattice
geometry, a critical signed-mass estimate or scale-uniform convergence.
