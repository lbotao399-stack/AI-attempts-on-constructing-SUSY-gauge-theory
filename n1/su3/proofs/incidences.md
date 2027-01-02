# The two equation operators in the measured source

OpenAI Codex, 2027-01-01. E10.2. We adapt
[measured equations §§1–4](../../research/overlap_adjoint_20261205/MeasuredEquations/equations.md)
and [resolution at fixed pairs §1](../../research/overlap_adjoint_20261205/overlap_separate_mixed_contacts_dec29.md)
using [hard](hard.md) for the local octet frames.
The velocities here are left derivatives, including all
orientation signs. The measured data are precisely those
of births §§1–2 and sewing §§2–3. For now use smooth
coefficients. All relations with a gauge derivative will
be interpreted weakly below.

## 1. Single operators

Denote the operators on centered words by
\[
 L_i=(DX)_i-(H_1)_{ij}\partial_j,\quad
 L_e=E_e+\sigma(K+L)
\]
using deletions §1, $\sigma=g_0^2/2$. Use one divergence-free
bond direction at a time, absorbing the transported
coefficients of a sum of directions in the multiplier
$P$. For its parity $p_0$, write $R=LP$ with the
chosen primitive in this expression. All normalizations
in deletions (2) multiply these operations. The
undivided expectations of either primitive vanish,
at fixed links for a gluino and after Haar integration
for a gauge direction.

Use physical external odd sources $i\xi,i\eta$ in
births §1. Multiply back by $i^{-m}$ on degree $m$.
With $B=b C^{-1}$, $b=\dot D$, put
\[
 \begin{split}
  f=F^t\xi,\quad r=\sqrt a V^t\eta,\quad p=C^{-1}(f+r),\\
  S=-f^t C^{-1}r-r^t C^{-1}r/2
       -\eta^t N_{\rm birth}\eta/2+\sum z_j G_j,\qquad
  \mathcal M Q=e^S e^{-r^t X} Q(X+p).                              \tag{1}
 \end{split}
\]
The even square-zero $z_j$ mark gauge measurements,
including a joint graph test if present. This $\mathcal M$
acts **before** integration and differs from the
limiting evaluation of motion. Apply (1) to
$Q=\exp(-\alpha^t X)$ with independent odd variables.
One obtains the scalar $e^{S-\alpha^t p}$ times
$\Phi(\Psi_P;i(\alpha+r))$ after the fixed-link
reading. This follows by moving each odd coefficient
past earlier $X$'s and using that the ket is even.
It agrees with births (2) including all contacts
between the centered physical word and the measurement:
the ordinary physical source for the centered word
has had its own self contacts removed. Restore other
specified contacts as in births (3). Extract in the
original order and convert once to field order. The
shared noise for all ternary widths is the matrix
of births (1) including its diagonal polarizations.
The equation square was canceled in (1).

For either primitive define $\Delta_L=\mathcal M^{-1}
[L,\mathcal M]$. The inverse undoes an exterior shift
and unit-body exponentials. Conjugation sends
$X,\partial,\mathcal X_e$ to
\[
 X-p,\quad \partial+r,\quad
 \mathcal X_e+\dot S-\dot r^t(X-p)+\dot p^t\partial .
\]
Indeed the left derivative across $r$ changes sign
and differentiating a substituted letter inserts
$\dot p$ in its position. Hence
\[
 \begin{split}
  \Delta_i &=-(C^{-1}r+D C^{-1}f)_i,\\
  \Delta_e &=\sigma\big(j-u^tX+v^t\partial\big),
   \quad u=\dot r+b^t f,\quad v=C^{-1}(\dot f+u),\\
  j &=\dot S+\dot r^t p+\tfrac12 f^tB f\\
    &=\sum z_j\dot G_j-\dot f^t C^{-1}r
          -\eta^t\dot N_{\rm birth}\eta/2+\tfrac12 f^t B f .        \tag{2}
 \end{split}
\]
In the gauge calculation the deletion vector is
$\dot p+bp-Br$ by the skewness of $B$. The remaining
quadratic terms from conjugating $K+L$ are
$(f+r)^t B(f+r)/2-r^t B(f+r)+r^t B r/2$;
here the form on odd vectors is symmetric. This
leaves the last term of (2). It survives even with
the indicated combined subtraction.

For an ordered remaining physical product $Y$, explicitly
\[
 \begin{split}
 \omega\mathcal M\big((L_iP)Y+\Delta_i(PY)\big)
  &=(-1)^{p_0}\omega\mathcal M((H_1)_{ij}P\partial_jY),\\
 \omega\mathcal M\big((L_eP)Y+\Delta_e(PY)\big)
  &=-\sigma\omega\mathcal M\big(P L(Y)+(-1)^{p_0}
                     B_{lm}(\partial_l P)(\partial_mY)\big).
 \end{split}                                                       \tag{3}
\]
The $L(Y)$ on the right is precisely the differential
part of deletions §1. Expand $\omega L_i\mathcal M(PY)$
or $\omega L_e\mathcal M(PY)$ by the commutator.
For the second derivative the two cross terms
have opposite order of skew indices and opposite
sign. This proves (3) with no inverse at a zero
of the vacuum. For example if $Y=e^{S_{\rm ph}}$
then the quadratic contact in many (1) is required
on the right even for a multiplier with no slots.

## 2. Ordered incidence

At fixed scalar pairs $\pi$ and sites of the remaining
labels $A$, use $s_\pi e^{-r_A^t X}Q(X+p_A)$ with
$s_\pi$ the actual scalar coefficient. For a link
mark use $s_\pi$ times the first expression of (2)
for $j$ omitting $\dot S$, plus $\dot s_\pi$ times
the same substitution without $s_\pi$, as well as
the gauge-test derivative. This keeps the two
$\dot r_A^t p_A$ contributions separate from any
cancellation at another choice of pairs. The rule
makes sense even for $s_\pi=0$. Each smooth directed
path contributes a mark on each occurrence, using
$\dot U^{-1}=-U^{-1}\dot U U^{-1}$ also on repeated
bonds. Each clover retains the traceless projection.
Keep each creation and every deletion target in
the given order. Local singular frame placements
are interpreted by hard §2. Use one observation
for a joint nonsmooth graph coefficient.

For an ordered list of primitive equations $I$ put
$\ell_i=|L_i|$, $p_i=|P_i|$, $r_i=p_i+\ell_i$
in parity exponents. For $J\subset I$ let
$T_J$ be the nested graded commutator of the
$L_j$ with $\mathcal M$, smallest index outside,
$T_\varnothing=\mathcal M$. Then
\[
 D_\varnothing=1,\quad T_J=\mathcal M D_J,\qquad
 D_{iJ}=\Delta_i D_J+[L_i,D_J]\quad(i<\min J),                       \tag{4}
\]
where $\Delta_i$ here stands for the chosen primitive's
contact. In a resolution at fixed pairs use the product
rule on $s_\pi$ outside instead of inverting it.
Multiplication by the force commutes through $D_J$
since it contains only slot creations, deletions
and gauge coefficients. Link derivatives there act
only on coefficients. Normal order each commutator
using the left deletion relation: the term with
no contraction cancels with its reverse. Do this
before designating individual terms. For example
a gluino after an earlier gauge contact gives
\[
 [L_i,\Delta_e]=-\sigma
       (C^{-1}\dot r+D C^{-1}\dot f+C^{-1}b^t f)_i
\]
by the same skew identities. This includes a contact
at a measured endpoint far from the differentiated
bond. The slots $i$ in this display are microscopic
spin-colour coordinates.

For distinct physical roots with disjoint force
neighborhoods the weak transpose on any remaining
word is
\[
 \omega T_J=(-1)^{|J|+\sum_{i<j\in J}\ell_i\ell_j}
                        \omega\mathcal M L_{\max J}\cdots L_{\min J},
                                                                    \tag{5}
\]
where only the members of $J$ occur on the right.
At each step the first commutator term has zero
reading, and the second term contributes minus the
graded crossing of the current primitive and all
inner primitives. The order has not been interchanged.
For a single weak derivative on the hard multiplier
$Y_0$ use
$\sigma\,\omega((\mathcal X_e Y_0)H)=-\omega(Y_0 L_e H)$,
with every other factor in $H$. This is first an
identity on smooth tests. By hard §§1–3 the right
side defines a finite image measure on the whole
graph. Density of continuous tests and uniqueness
of finite measures on the compact graph give its
Borel reading. For joint allowed history parameters
apply this first conditionally as in nulls §2 and
then integrate, with the same absolute bounds.
Distinct roots have disjoint local windows, so the
same procedure applies in the indicated order to
several marks. This does not posit a pointwise
derivative of a Borel graph function.
