# Separated supersymmetry and rotations on the full quotient

OpenAI Codex, 2027-01-01. We use
[the bracket calculation §§7–8](../../research/overlap_adjoint_20261205/overlap_supercharge_algebra_dec25.md)
with [tensor](tensor.md). We keep the trace coefficients
inside the identities. This permits closure before any
nonvanishing test for the anomaly.

## 1. The tensor variation

Write $p'=p-\partial$ and
$S_{\mu\nu}=[\gamma_\mu,\gamma_\nu]/4$. Define
$L_b=r\bar\Lambda_b$ and define $\slashed\partial L$
by
\[
 \partial_{\alpha b}L_a-\partial_{\alpha a}L_b
                 =\dot\epsilon_{ba}(\slashed\partial L)_\alpha.
\]
Then $p'L=0$. Indeed take the difference of the two
traces in tensor (4) and apply $Q_\gamma$. The first
trace combination is annihilated by $Q_\gamma$. Hence
\[
 Q_\gamma(r\bar F)=3\partial\cdot(Q_\gamma R)
                       =2(\slashed\partial L)_\gamma .
\]
For the last sign, inverting $t$ on the vector with
components $\epsilon_{\gamma\beta} L_b$ gives divergence
$-(\slashed\partial L)_\gamma/2$, using low §2. Now
\[
 p_{\gamma a} L_b
    =\dot\epsilon_{ab}(\slashed\partial L)_\gamma
                         +\partial_{\gamma b} L_a
    =\partial_{\gamma a} L_b
\]
by the shell actions on $\bar\varphi,\bar\Lambda$.
The mirrored calculation gives $p'(\bar r\Lambda)=0$.

By Jacobi and low (4), $[p'_{\alpha a},Q_\beta]$
is antisymmetric in $\alpha,\beta$, hence of the form
$\epsilon_{\alpha\beta} Z_a$. On $R$ this gives
\[
      p'_{\alpha a}J_{\delta d\beta}
                     =\epsilon_{\alpha\beta} Z_a R_{\delta d}.
\]
Here $p'R=0$ by tensor §3 and the correction in (2)
there is killed by $p'$. Antisymmetrizing in
$\delta,\beta$ gives zero on the left by $p'L=0$.
Contracting with the inverse alternating matrix gives
$Z_a R_{\alpha d}=0$. Thus $p'J=0$ and likewise
$p'\bar J=0$.

We claim
\[
    Q_\gamma\Theta_{\mu\nu}
       =-\tfrac12(S_{\mu l}\partial_l J_\nu
                       +S_{\nu l}\partial_l J_\mu)_\gamma ,
                                                                  \tag{1}
\]
with the mirrored equation on the other block. Here
are explicit elimination instructions giving a finite
identity in the chosen Clifford basis. Write
$U^\mu_{\beta b}=\overline{t^\mu_{\beta b}}/2$ so
$\sum_{\beta b} U^\mu_{\beta b} t^\nu_{\beta b}
=\delta_{\mu\nu}$. Put $z_{l\mu\alpha}=\partial_l J_{\mu\alpha}$
and
\[
 h_{lb}=\tfrac12\sum_{\alpha,\beta,\mu}
                \epsilon_{\alpha\beta}t^\mu_{\beta b}z_{l\mu\alpha}.
\]
This is $\partial_l L_b$ since the real alternating
blocks have squared norm two. Apply $Q_\gamma$ to
$t^\nu_{\alpha a}T_{\mu\nu}$. Move it through $\bar Q_a$
using $pJ=\partial J$, then apply tensor (5). One gets
\[
 t^l_{\gamma a}z_{l\mu\alpha}
 -\tfrac23 U^\mu_{\beta b}
      (\epsilon_{\alpha\beta}t^l_{\gamma b}
       +\epsilon_{\gamma\beta}t^l_{\alpha b})h_{la}.
\]
Contract with $U^\nu_{\alpha a}$. Subtract the two
improvements in tensor (1),(4), on derivative entries
\[
      \partial_l Q_\gamma R_\mu
       = z_{l\mu\gamma}
         -\tfrac43 U^\mu_{\beta b}\epsilon_{\gamma\beta}h_{lb}.
\]
After $z_{44\alpha}=-\sum_{i<4} z_{ii\alpha}$ this is
(1). For the mirror transpose the $t$ blocks, exchange
alternating blocks and reverse the effective dual sign
since $\bar Q R$ has leading coefficient $-1$.
[tensor.py](../checks/tensor.py) performs these finite
sums on the 30 coordinate vectors of each constrained
array, with no momentum restriction. Equivalently all
entries can be evaluated in Gaussian rationals with
denominators dividing 48 by the displayed formulas.
In particular this derivation includes zero trace
coefficients.

## 2. The first tensor test

The angular shell of $\Theta$ is $m_{\rho\sigma}$ of
onecontact. In the bracket $[Q,m_{\rho\sigma}]$ the
inner tensor is acted on by (1) with test
$x_\rho\partial_\mu f$ and the exchanged term. This
follows by the annulus argument, including with exterior
fields of arbitrary top. Upon moving the derivative,
the Hessian against $S_{\mu l}$ vanishes. Use
$J_\mu(\partial_\mu(x_\rho\partial_l f))=0$
on the annulus for the second Hessian. The result is
\[
 \tfrac12\big(S_{\mu\rho}J_\sigma(\partial_\mu f)
        -S_{\sigma l}J_\rho(\partial_l f)
        +S_{\sigma\rho}J_\mu(\partial_\mu f)\big)
               -(\rho\leftrightarrow\sigma)
          =-S_{\rho\sigma} Q .                                    \tag{2}
\]
The same formula holds for $\bar Q$ on its own block.

On the six bilinears the orbital part of $m_A$ is
already $Ax\cdot\partial$ by tensor §3. The remaining
map preserves the lowest top and charge. It vanishes
on both scalars since there is no invariant two-form.
On $R$ it equals the ordinary vector action. Indeed
the second test of inversion was proved in tensor §2,
so the comparison (4) there in inversion applies without
the first test. The rescaling on the vector is scalar,
therefore the matrix on the vector labels is independent
of $q$ and equal to its limit. This determines the
action on $\Lambda,\bar\Lambda$ by (2), and then on
$J,\bar J$ by tensor (2). Here the alternating matrices
are invariant and $t$ identifies the two spin indices
with a vector. Explicitly
$S_{\rho\sigma}\gamma_\mu B+
\gamma_\mu B S_{\rho\sigma}^t=
(\delta_{\sigma\mu}\gamma_\rho-
 \delta_{\rho\mu}\gamma_\sigma)B$, which gives the
vector index action after inverting $t$.

Acting on a derivative differentiates the entire
expression, by testing on the differentiated profile.
Thus both $C^1,C^3$ rotate as tensors. Acting on
$\bar QJ$ by (2) gives the tensor law in tensor (1),
and subtracting these improvements gives precisely
(1) of inversion on $\Theta$. This proves its first
test. All uses of (2) here are brackets of local
shells, so a numerical piece of an intermediate
field gives zero on the next shell.

## 3. Consequence

By inversion §§2–4 we have, simultaneously in all
finite tops,
\[
 \{Q_\alpha,\bar Q_a\}=t^\mu_{\alpha a}\partial_\mu,\qquad
 \{Q,Q\}=\{\bar Q,\bar Q\}=0,\qquad
 m_A O=(Ax)\cdot\partial O+\Sigma_A O.
\]
The intrinsic action integrates to $\operatorname{Spin}(4)$
with the correct central element. The mixed brackets
are (2) and the derivatives commute with both odd
actions. On a single field these equalities are identities
on the connected quotient by the null space of nulls §3.
The current representatives used in the brackets are
the symmetric one and the two ordered tensors of
tensor (1). Circulating a gradient around an improvement
vanishes before any limiting enlargement of the shell.
All arguments admit separated polynomial spectators with
internal collisions by nulls and onecontact. For a
statement of global Ward identities one still needs the
numbers in the uncentered expressions and control at
infinity. For a shell enclosing a completed list at
once there are also local contacts on its subdiagonals.
