# The original axial identity with the index and the two gauge responses

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap B08.5, C15 and C17. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [the connected response (1)–(3)](overlap_neutral_decay_response_dec24.md)
through **2e3412669c537f8eb3547fc2a4cac75c51edbd43**,
and now take $m=0$. Use $k\le2$ ordered gauge derivatives
as in that note, including their cells in every diameter.
All orders of entries below are fixed.

## 1. A local estimate with an extensive insertion

Let $\gamma$ denote the chirality in
[the thermal chiral sum rule §1](overlap_quartic_chiral_flow_dec16.md).
The index is $\nu=\operatorname{Tr}\gamma(1-D)$.
For any nonempty list $F_1,\ldots,F_r$ of entries in
[derivatives §1](overlap_neutral_decay_derivatives_dec24.md)
of combined order $k$,
$$
 \boxed{\displaystyle
    \|\operatorname{cum}_c(\nu,F_1,\ldots,F_r)\|_{q_k}
         \le C_r e^{-c_r\beta^{1/32}-c_r D_*/b^8}.}                \tag{1}
$$
Here $D_*$ is the diameter of the locations other than
the index. First expand the trace, with at most $12b^4$
diagonal entries per cell. Derivatives (5) at the added
location gives a spatial estimate with prefactor
$C_r\beta^{80} b^{36}$, keeping half the exponent to sum
the cells. The result also holds with the chirality matrix
in the trace since it acts on fixed spin slots at one site.

For the small factor in (1) start with the covariance
of $\nu$ and a product $P$ of these entries. In the paired
formula of [mixing §2](overlap_neutral_decay_mixing_dec24.md)
separate out the data on which any location of $P$ is
frozen. This event has probability at most
$C_r e^{-c\beta^{1/32}}$. On this part expand the index
in diagonal entries. Each paired difference product with
this indicator has norm at most
$C_r\beta^{24}e^{-c_r\beta^{1/32}}$ by derivatives (1),
conditional Jensen and the gap between the reciprocal
exponents there. It also has the spatial estimate of
derivatives (2) with exactly this indicator. Take the
geometric mean and sum the diagonal entries. The sum
costs only $C_r b^{36}$ and all powers are absorbed in
the first exponential.

On the complementary data all locations have height
zero and the incident faces at any log derivative have
bounded inverse margin. Indeed their hard links and
coarse faces are within the unmarked neighborhood of the
indicated locations. Thus $P$ uses derivatives (4) with
$H=0$. On the remaining balls $\nu$ is constant at
fixed signs by continuity, the Wilson gap and integrality.
A swap of a whole component $I_i$ costs at most
$C b^4 |I_i|$ in $\nu$, by the Wilson difference estimate
in [changes §1](overlap_neutral_decay_changes_dec24.md)
summed over the diagonal blocks. The ordinary ball
covariances vanish. In the flip term use weight $Cb^4$
on each index cell. Its sum against the connection
estimate (3) of mixing costs at most
$C_r b^{36} e^{-c_r\beta^{1/32}}$ per fixed other cell
in the $L^{q_k}$ estimate. The remaining weights from
balls (4) and the localized $P$ have sums bounded by
fixed powers of $b,\beta$. This proves the small factor
for the covariance on all data.

Center $\nu$ by $E_c\nu$ in the cumulant. The block
containing it is now such a covariance, or vanishes.
Use derivatives (1) on the remaining blocks as in
derivatives §3, allowing $64$ on a covariance of order
zero. Combining with the earlier spatial estimate proves
(1). A bound on the norm of the entire index itself would
introduce the volume here.

## 2. The polynomial identity and its differentiated coefficients

On the positive body use the matrix of the thermal sum rule,
$$
   A=(1+t_b)(1-t_b Q_b L_b^{-1}Q_b^T),\qquad
   s_b=(1+b^{-1})/2,\qquad B=C'A/s_b .
$$
Then $A^T C'=C'A$, $A^\dagger=\gamma A\gamma$,
$2A\gamma A=\gamma A+A\gamma$ and
$\operatorname{Tr}\gamma A=-\nu$. The trace identity uses
injectivity of $Q_b$ on $\ker D$ on this support.
Use the substitution $\chi_b=\sqrt{s_b}\psi$ for reading
coefficients, and put
$$
   q=\psi^T C'A\psi/2,\qquad F=\log E_c e^q,\qquad
   \mathcal T=(\gamma C'^{-1})^{ij}\partial_i\partial_j ,
$$
where these $\partial_i$ are left odd derivatives.
Let $\mathcal S$ differentiate the substitution
$\psi\mapsto e^{t\gamma}\psi$ at zero. In every degree,
$$
 \boxed{\displaystyle
 \mathcal T F+\mathcal S F+
     (\gamma C'^{-1})^{ij}(\partial_i F)(\partial_j F)
      =-E_c\nu-\frac{E_c[(\nu-E_c\nu)e^q]}{E_c e^q}.}              \tag{2}
$$
Indeed $\mathcal T q=-\nu$ and
$(\gamma C'^{-1})^{ij}(\partial_i q)(\partial_j q)
=-\psi^T C'A\gamma A\psi=-\mathcal S q$.
Use the left product rule on $e^q$, average and use
it again on $e^F$ as in [first axial (2)](overlap_hard_correlations_axial_dec24.md),
blob **d3bf2107dfe346ccc63dd0a540d79dfada9649ba**.

A nonconstant coefficient of the quotient in (2) uses
the signed matching sum of the cumulants in (1), with
entries of $C'A$. Its first two coarse derivatives
use the insertion rule of derivatives §3. The ordinary
derivative of $\nu$ on the admitted region vanishes.
At finite volume multiplication by this bounded integer
preserves the undivided zero extension with all needed
derivatives on the collar. At internal body zeros use
[rotations §3](overlap_neutral_decay_rotations_dec24.md)
on the undivided retained coefficients. Thus (1) also
bounds each differentiated coefficient, including every
inserted gauge location. The derivative of the scalar
mean uses the same argument for $k>0$. No smallness
of the undifferentiated scalar $E_c\nu$ is asserted.

All contractions in positive degree on the left of
(2) are absolutely summable over the contracted slot
in the indicated norms. Use response (2) and its first
line for each factor, and the shared cell for the two
odd derivatives in the product. At two gauge derivatives
split one per factor use $17/8$ on each. If one factor
has both derivatives, its product with the other can
use $L^1$ by $17/16$ and $17$, or retain $17/16$ by
the uniform undifferentiated bound on the other and
use the joint spatial argument below.
For this last assertion use derivatives (1) on every
term in the differentiated conditional moment expansion:
at order two its $9/8$ bound leaves room for $64$ on
an undifferentiated factor. To retain decay from both
factors, interpolate this product estimate with the
one using $17/16$ and $\infty$ as follows. Use the
$9/8$ bound without decay and the spatial estimate in
$17/16$ to get decay at any intermediate exponent,
then use the remaining reciprocal gap on the other
factor by response (2) at order zero. The same applies
to one derivative. The sum of the two diameters dominates
the external diameter, and the free sum costs $C_r b^{32}$
with half the exponent left. At degree $2r$ the coefficients of $F$ are $s_b^r W_J$.

## 3. Quadratic and quartic

With $M=E_c A$ put $V=\operatorname{Re}M-M^\dagger M$.
The degree-two identity has
$$
   0\le V=E_c[(A-M)^\dagger(A-M)]\le\tfrac14\,1,\qquad
   \mathcal T F_4=-\psi^T C'\gamma V\psi
          -\tfrac12\psi^T C'\operatorname{Cov}_c(\nu,A)\psi ,
$$
by the thermal sum rule (3). For the comparison set
$A_s=s_b(C')^{-1}B_s$. In the next display $\partial_i$
is again the hard coordinate derivative of jets §1,
holding the comparison projection fixed. For individual
retained slots $u,v$,
$$
 \boxed{\displaystyle
 \left\| \left[\beta V-(E_c\partial_i A_s)^\dagger
                 (K^0)_{\rm inv}^{ij}(E_c\partial_j A_s)
                \right]_{uv}\right\|_p
  \le C_p b^{98}\beta^{-\kappa/4}e^{-c_p d(u,v)/b^8}.}               \tag{3}
$$
This holds for every fixed finite $p$. In the sum for
$V_{uv}$ apply response §2 to the two arguments
$\overline{A_{zu}},A_{zv}$ separately at each $z$.
The proof there applies to an individual cumulant,
with or without conjugation and repeated slots.
Here $H(2,0)=66$. Sum over $z$ with half the decay left,
costing $C_p b^{32}$. This proves (3). The summed error
over $v$ also vanishes since $130\kappa/1000<\kappa/4$.
This identifies the leading positive contraction for
the interacting conditional law. It does not identify
the soft-mass coefficient of the fully renormalized
theory with a zero of a physical Ward condition.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
