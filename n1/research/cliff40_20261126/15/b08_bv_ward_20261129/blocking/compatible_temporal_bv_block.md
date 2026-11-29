# Exact temporal BV pushforward with the original Ward sources

Author: ChatGPT, GPT-6 Astra Pro, internal agent `bv_block_36`.
Human operator: Li Botao. Date: 29 November 2026.

**Input:** PR #219, commit `cf04f3e55e27f4948e592b68417876e33a29ad59`, tree
`9a43dba02d745ee335ab9bdf45a4da23f3d2e754`. This is a finite-regulator
method theorem in the original Wilson–Majorana route. It does not provide
an integrated signed center, a response-determinant exclusion, or a tuned
mass. The score remains the reviewed `1011/25`.

The original action, source convention and odd variation are equations
(15)–(22) of `inputs/current_and_ward.md`, immutable Git blob
`05529a8a27a14f7d99d927dc5f1daac5a51e85f5`. The inherited complete
Gaussian/source derivative is `inputs/source_link_derivative.md`, blob
`8261e7faf6e091ec349537aafd12b888e89cb17b`. Its identities are reused,
not claimed as new results. The present addition is an explicit compact
temporal block, its odd-cotangent lift, and the source-inclusive BV
pushforward on that same physical measure.

## 1. An actual local block of the prescribed lattice

Take any admissible original period, with `3|N`, `N>=36`, original
separated current time `t=N/3`, and the original mass interval
`-1/2592 <= m <= 1/2592`. No time coordinate is rescaled. At every
spatial site replace the two temporal links from time zero to time one
and from time one to time two by their product and the second link:

\[
 V_{\boldsymbol x}=U_{(0,\boldsymbol x),0}
                         U_{(1,\boldsymbol x),0},\qquad
 W_{\boldsymbol x}=U_{(1,\boldsymbol x),0},\qquad
 U_{(0,\boldsymbol x),0}=V_{\boldsymbol x}W_{\boldsymbol x}^{-1}.
 \tag{1}
\]

The new letters in (1) denote exactly these two link coordinates.
Integrate all `W`, every spatial link based at time one, and every
Majorana coordinate on time one. Each spatial site contributes all
four spinor and all three adjoint coordinates, hence the fine Berezin
dimension is `12 N^3`. Retain every other variable. Gauge integration
uses normalized Haar measure on the entire group, with no collar or
restricted field sector.

For each fixed `W`, right invariance gives

\[
 dH(U_{(0,\boldsymbol x),0})dH(U_{(1,\boldsymbol x),0})
 =dH(V_{\boldsymbol x})dH(W_{\boldsymbol x}).                 \tag{2}
\]

The fermion coordinates are not gauge-rotated in this change, so their
Berezin Jacobian is one. The ordering moving the full fine slice past
any other full slice has sign `(-1)^{(12N^3)^2}=1`; its charge-matrix
normalization factors into the fine and retained charge-matrix
normalizations. There is no discarded Jacobian.

The seam from time `N-1` to time zero is untouched. Its antiperiodic
Majorana sign remains in the original action. The full forward arc
from zero to `t` still contains its original number of links: its first
two links now occur through (1), while their fine dependence remains
inside the exact integral. The complementary arc is unchanged. This
is a local exact integration at fixed `N`, not an assertion of a new
nearest-neighbor Wilson theory on a lattice of period `N/2`.

The original `chi(0)` is retained as an insertion before integration.
Its electric four-leaf clovers contain the links in (1) and spatial
links at time one. Its blocked image therefore contains their full
fine-gauge average. The original `chi_a`, `S_{0,a}`, `T_{0,a}`, both
spinor readouts, and their order are not replaced by new coarse
operators of the same formal appearance.

## 2. Cotangent lift and the finite BV coefficient

Use the even-source convention fixed in the companion BV proof:
the commuting antiperiodic spinor `xi` enters the original odd
derivation `Q_xi`; the odd external source `eta` is on the left of the
odd original insertion. The exponent is

\[
 -S_{\rm total}+\eta\chi_a+H_\xi,\qquad
 H_\xi=\sum_A(-1)^{\epsilon_A}z_A^*Q_\xi z^A.               \tag{3}
\]

Here `z` are complete field coordinates, `epsilon_A` is their parity,
and `z_A^*` are their opposite-parity cotangent coordinates. The sum in
(3) is notation for the cotangent pairing, not a spinor truncation.
With left derivatives, the density BV Laplacian is

\[
 \Delta_\rho=\sum_A(-1)^{\epsilon_A}\rho^{-1}
        \partial^L_{z^A}\bigl(\rho\partial^L_{z_A^*}\bigr),
 \qquad (H_\xi,F)=Q_\xi F.                                \tag{4}
\]

The physical Haar–Berezin density fixes `rho`. Equation (4) is used in
coordinates and transported as the density BV operator. In the
repository's noncommuting left-multiplication link frame its correction is
retained; replacing it by only the sum of frame derivatives would not
define the full BV operator.

Let `v_0` and `v_1` denote the original left-trivialized variations of
the two links in (1). Directly differentiating the product gives

\[
 Q_\xi V=(v_0+\operatorname{Ad}(U_{(0,\boldsymbol x),0})v_1)V,
 \qquad Q_\xi W=v_1W.                                    \tag{5}
\]

The invariant Lie-algebra pairing defines the link antifields. The
cotangent lift, with all antifields placed before the corresponding
odd coefficients, is

\[
 \begin{aligned}
 U_{(0,\boldsymbol x),0}^*&=V_{\boldsymbol x}^*,\\
 U_{(1,\boldsymbol x),0}^*&=
     \operatorname{Ad}(U_{(0,\boldsymbol x),0}^{-1})
                  V_{\boldsymbol x}^*+W_{\boldsymbol x}^*.
 \end{aligned}                                           \tag{6}
\]

Indeed the original link part of `H_xi` becomes precisely the pairing
of `V*` with the first coefficient in (5), plus that of `W*` with
`v_1`. All other antifields are unchanged. The field dependence in
(6) is necessary; deleting it loses the first term transported from
the second link in (5).

Set the antifields of all integrated variables to zero and integrate
their fields over the complete Haar–Berezin fiber. This is the BV
pushforward meant here. Its coefficientwise identity is

\[
 \begin{aligned}
 &\Delta_{\rm retained}
  \int_{\rm fine}e^{-S_{\rm total}+\eta\chi_a+H_\xi}
                           \big|_{z_{\rm fine}^*=0}\\
 &\hspace{8mm}=
 \int_{\rm fine}
       \Delta_{\rm full}e^{-S_{\rm total}+\eta\chi_a+H_\xi}
                           \big|_{z_{\rm fine}^*=0}.
 \end{aligned}                                           \tag{7}
\]

To prove (7), use (2) and the cotangent lift to split the density BV
operator into retained and fine coordinate terms. Retained derivatives
commute with finite compact integrals and finite Berezin sums. Every
fine even-field divergence integrates to zero by Haar invariance;
every fine odd-field derivative integrates to zero by Berezin
integration by parts. The fine odd dimension is even, so this
pushforward has no extra odd parity. A partition of unity in ordinary
link charts proves the same identity globally; chart-boundary terms
cancel. This derivation includes the nonholonomic frame terms through
the globally defined density operator.

The original vector field is divergence free. Taking the coefficient
linear in the supersymmetry ghost and in the left source `eta` in
(7), then setting retained antifields to zero, gives exactly

\[
 \boxed{
 [\Delta_{\rm retained}(\hbox{blocked density})]_{\xi\eta,\,z^*=0}
 =\int_{\rm fine}e^{-S_{\rm total}}
       \bigl[(Q_\xi S_{\rm total})\chi_a-Q_\xi\chi_a\bigr].
 }                                                        \tag{8}
\]

No hypothesis `Q_xi^2=0` is used: (8) is the first-ghost coefficient,
not a full quantum-master-equation solution. Fine integration
generates retained antifield coefficients of higher order when the
full formal exponential is kept. There is no justification for
discarding them or for identifying the retained first coefficient
with an unmodified Wilson supersymmetry variation.

For general antiperiodic `xi`, `Q_xi chi_a(0)` in (8) includes the
variation of every clover link and the Majorana variation. It must be
integrated with the same fiber. For the original local Ward readout,
choose `xi` supported at `t=N/3`. Since `t>=12`, the original probe's
finite link support is disjoint, and `Q_xi chi_a(0)=0` as an exact
original polynomial. This support statement is applied only after
the full source identity has been established. No induced source
term may be discarded merely because its isolated blocked value
vanishes.

Integrating the retained variables in (8) recovers the original
signed equation `s_i+b_i+m c_i=0` for each of the same two readouts.
The sign follows from `Q_xi(eta chi_a)=-eta Q_xi chi_a`; it is not a
choice of a new current orientation.

## 3. The fine Gaussian is uniformly invertible; the physical response is not certified

Before fine-gauge integration, write the original skew Majorana
matrix in retained/fine blocks. Subscripts below refer solely to
that partition, and `A=CD_W(m)` is the original full skew matrix:

\[
 A=\begin{pmatrix}A_{rr}&A_{rf}\\A_{fr}&A_{ff}\end{pmatrix},
 \qquad A_{fr}=-A_{rf}^T.                                 \tag{9}
\]

The complete fine Wilson operator on the single time slice is

\[
 D_{ff}=m+4-\frac12\sum_{i=1}^3
       [(1-\gamma_i)T_i+(1+\gamma_i)T_i^\dagger].          \tag{10}
\]

Each spatial shift is unitary, and each `gamma_i` is Hermitian.
Thus

\[
 \frac{D_{ff}+D_{ff}^\dagger}{2}
  =(1+m)1+\frac12\sum_{i=1}^3(2-T_i-T_i^\dagger)
  \ge(1+m)1,
 \qquad
 \|D_{ff}^{-1}\|\le\frac1{1+m}\le\frac{2592}{2591}.        \tag{11}
\]

The charge matrix is unitary, so the same norm bound holds for
`A_ff^{-1}`. This is a genuine all-link, all-volume estimate valid
also at `beta_N=4 log N`. It is a fine-block inverse estimate only.
It gives neither a bound for the complete physical inverse at
negative mass nor a lower bound for the original response determinant.

The exact retained skew matrix and the conditional fine mean are

\[
 A_{\rm retained}=A_{rr}-A_{rf}A_{ff}^{-1}A_{fr},\qquad
 \langle\lambda_f\rangle_{\lambda_r}
            =-A_{ff}^{-1}A_{fr}\lambda_r.                 \tag{12}
\]

For two original ordered linear source rows `F_1,F_2`, split each
row according to (9). The complete fine contraction and retained
mean row are

\[
 \begin{aligned}
 K_{12}&=F_{1f}A_{ff}^{-1}F_{2f}^T,\\
 R_s&=F_{sr}-F_{sf}A_{ff}^{-1}A_{fr},\qquad s=1,2.
 \end{aligned}                                           \tag{13}
\]

These letters denote the actual conditional contraction and row,
not an altered probe. Direct finite Berezin integration gives

\[
 \begin{aligned}
 &\int d_C\lambda_f\,e^{-\lambda^TA\lambda/2}
                         (F_1\lambda)(F_2\lambda)\\
 &\quad=\frac{\operatorname{Pf}A_{ff}}{\operatorname{Pf}C_f}
      e^{-\lambda_r^TA_{\rm retained}\lambda_r/2}
                   [K_{12}+(R_1\lambda_r)(R_2\lambda_r)].
 \end{aligned}                                           \tag{14}
\]

With odd sources on the left, the coefficient of `eta_1 eta_2` is
minus (14). Equivalently the complete source exponential has the
fine-contraction factor
`exp(-eta F_f A_ff^{-1} F_f^T eta/2)` and the retained mean factor.
All higher source coefficients are retained. A cubic original
variation uses its complete conditional three-field polynomial,
including every term with one internal pair and one uncontracted
mean. The product with the original odd probe includes all ordered
two- and four-position contributions.

The remaining fine-gauge integration acts on the full expression
(14), its ghost coefficients and all higher coefficients. In general
it generates interactions of every permitted retained Grassmann
degree. Replacing it by a quadratic retained action would change the
physical calculation.

## 4. Contacts after the block

For any even original-link variation, a mass derivative, or a
retained gauge-coordinate derivative, write `partial` for that one
explicitly chosen differentiation. Ordinary product differentiation gives

\[
 \begin{aligned}
 \partial A_{ff}^{-1}
   &=-A_{ff}^{-1}(\partial A_{ff})A_{ff}^{-1},\\
 \partial\operatorname{Pf}A_{ff}
   &=\tfrac12\operatorname{Pf}A_{ff}
                         \operatorname{Tr}(A_{ff}^{-1}\partial A_{ff}),\\
 \partial A_{\rm retained}
   &=\partial A_{rr}-(\partial A_{rf})A_{ff}^{-1}A_{fr}
       -A_{rf}A_{ff}^{-1}(\partial A_{fr})\\
   &\quad+A_{rf}A_{ff}^{-1}(\partial A_{ff})A_{ff}^{-1}A_{fr},\\
 \partial K_{12}
   &=(\partial F_{1f})A_{ff}^{-1}F_{2f}^T
       -F_{1f}A_{ff}^{-1}(\partial A_{ff})A_{ff}^{-1}F_{2f}^T
       +F_{1f}A_{ff}^{-1}(\partial F_{2f})^T,\\
 \partial R_s
   &=\partial F_{sr}-(\partial F_{sf})A_{ff}^{-1}A_{fr}
       +F_{sf}A_{ff}^{-1}(\partial A_{ff})A_{ff}^{-1}A_{fr}
       -F_{sf}A_{ff}^{-1}(\partial A_{fr}).
 \end{aligned}                                           \tag{15}
\]

The derivative of (14) is the sum of the derivative of its
Pfaffian, the insertion `-lambda_r^T(partial A_retained)lambda_r/2`,
the derivative of `K_12`, and both ordered derivatives of the retained
mean rows. The Wilson gauge factor also contributes
`-(beta/4)(partial S_W)` for a link derivative. For the probe clover,
`partial F_s` differentiates every original forward and inverse
link occurrence after (1). Equations (15) retain the source contacts
even on a zero of a final source coefficient.

After the retained Berezin integration the same equality is an
identity of complete complementary Pfaffian minors. No inverse of
`A_retained` or of the complete physical matrix is needed in the
general theorem. At their zeros, the polynomial minor formula is
used directly. Only the uniformly invertible fine block is inverted.

The original normalization is also retained. With the original
mass insertion `Sigma=(1/2) sum_x lambda_x^T C lambda_x`, an
explicitly mass-independent original observable obeys, before or
after this block,

\[
 \partial_m\langle\mathcal O\rangle
 =-\langle\mathcal O\Sigma\rangle
     +\langle\mathcal O\rangle\langle\Sigma\rangle.         \tag{16}
\]

The fine Pfaffian derivative alone is not (16); the retained matrix,
row and contraction terms in (15), and the normalization derivative,
are all required. The corresponding full gauge response retains
the gauge action insertion and any explicit coupling dependence of
the original cubic variation. Odd field variations instead use the
graded product rule already fixed in (3)–(8); (15) does not silently
replace it by an ungraded rule.

## 5. Same determinant, same error question

Apply the exact block independently to each of the two gauge and
thermal histories defining the signed Ward numerator and physical
response determinant. Fubini then preserves each product and its
sign. Four independent histories are retained for the squared
residual. Identifying the two histories after the block would change
these quantities.

For exact evaluation the blocked and original values of `c_2`, the
signed numerator and the unfiltered determinant are identical.
Consequently (7)–(16) do not improve their relative conditioning.
No error is incurred by the exact block; an actual truncated
calculation would require an error bound relative to the same full
`c_2` and determinant. The fine inverse bound (11) alone supplies no
such relative bound. In particular, it cannot make a missing signed
integrated center or a missing determinant margin nonzero.

The first ghost coefficient of this fixed physical pilot is already
the nonzero Wilson action breaking. With `xi` external to the BV
field–antifield pairs, higher-ghost or higher-antifield terms cannot
cancel that first coefficient at zero antifields. A full QME claim
would first require additional data changing this situation with a
proved reduction to the original measure; relabeling the breaking
does not remove it. The missing data also include the
higher-ghost closure/completion for the original Wilson variation,
its gauge/translation and antifield terms with the original thermal
condition, and a proof that the complete blocked density retains the
claimed QME defect estimate. The identity (8) constructs the needed
first coefficient without assuming those missing data. It does not
make the higher-ghost terms vanish.

## 6. Executed finite checks and exact scope

`verify_compatible_temporal_bv_block.py` records three scientific
groups: the noncommuting SU(2) product/cotangent identity, a full
finite exterior-algebra BV pushforward with a compact Fourier
integration and nonzero insertion contact, and the exact Schur
Pfaffian/source/mass-response comparison on the shared complete
Wilson fixture. Internal assertions are not separately counted as
scientific groups.

The shared fixture integrates all 36 Majorana coordinates on
`3 x 1 x 1 x 1`, uses the original four-leaf clovers and all four
spinor outputs, the cap mass `1/2592`, noncommuting SU(2) links, and
the antiperiodic time seam. The block integrates its complete
12-coordinate time-one slice and retains all 24 other coordinates.
Its short-period supports overlap. It is therefore a method check,
not the original `N^4`, `t=N/3` separated-cut gauge integral, and not
a value of its physical numerator or determinant. Its fixed gauge
background is never promoted to an integrated sign.

The exact general identities hold for each actual original `N` and
at `beta_N=4 log N`. What remains absent is a trajectory-valid signed
center with an error smaller than that center at an admissible mass
where the original unfiltered determinant is excluded from zero, or
another proof of the required tuned family. There is no new
completion credit.
