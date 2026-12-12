# R175: exact Pfaffian positivity on the actual static trivial-holonomy thermal class

D06 Issue #300 / PR #303, Renko6626, native ChatGPT Astra, original
Wilson–Majorana, parent 842b9f9b999fb70c20a69a83a2cc2091f3a39ec4.
This excludes a class of possible finite-field sign witnesses for
R174, not an annealed sign estimate on generic fields.

Suppose the original compact gauge links admit a gauge with
trivial adjoint temporal transport and time-independent spatial
links. No spatial commutativity, small curvature or volume
assumption is needed. In one AP temporal Fourier block p put
\[
   B_p=\gamma_5(D_{\rm sp}+1-\cos p),\quad
   \Gamma=i\gamma_5\gamma_t,\quad
   H(p)=B_p+\sin p\,\Gamma.
\]
Here \(D_{\rm sp}=m+W_{\rm sp}+\sum_{i\,\mathrm{spatial}}
\gamma_i\nabla_i\) with the actual spatial periodic links.
\(B_p\) is Hermitian and \(\Gamma^2=1\). Since γ_t commutes
with scalar W and anticommutes with every spatial γ_i,
\((D_{\rm sp}+1-\cos p)^*\gamma_t=
\gamma_t(D_{\rm sp}+1-\cos p)\). With γ5-Hermiticity this gives
\(B_p\Gamma+\Gamma B_p=0\) exactly, without commuting
spatial covariant shifts. Hence
\[
             H(p)^2=B_p^2+\sin^2 p.
\]
The AP momenta at **even** temporal period N_t never equal
0 or π; \(s_{\min}D\ge\sin(\pi/N_t)>0\) on this entire
static class at every real mass. For odd N_t use the same
argument except at p=π, where Re D≥m+2 for the remaining
block. Thus at odd N_t it suffices that m>-1, and
no real zero occurs there either.

The original Pfaffian with the fixed positive large-mass
orientation is real and cannot change sign along this
actual homogeneous real mass line without a zero.
It is therefore strictly positive on the stated class.
This includes the literal weak horizontal E14 example in
the companion, though no claim is made about where it sits
in the actual measure. Small arbitrary changes with a
charge-compatible continuous path remaining within the
operator-norm mass-block gap retain sign. To look for a
negative sign one must leave this static trivial-adjoint-
holonomy gauge class; the theorem says nothing about
nontrivial time holonomy, time-dependent spatial transports,
or physical probability of negative signs. In particular
it does not remove R174's two-sign conditional qualifier,
prove a signed gradient gap, or pay any critical D06 source.

## Fixed original inertia and the broader adjoint-compatible static class

Write the full charge-skew matrix as \(A=L H\), \(L=-C\gamma_5\)
in the original convention. The unitary L is skew: \(C^T=-C\)
and \(\gamma_5^T=C\gamma_5 C^{-1}\), by transposing all four
Clifford factors. From \(A^T=-A\) we get \(H^T L=L H\).
Thus \(J_L=L^{-1}\mathrm{conj}\) is antiunitary,
\(J_L^2=-1\), and commutes with the Hermitian H. In particular
every actual signed eigenvalue, including negative ones, has
paired multiplicity.

To see the Pfaffian signature, choose a fixed orthonormal
\(J_L\)-paired reference basis; use a paired eigenbasis for H.
The unitary change between these bases commutes with \(J_L\),
so its congruence preserves L and its determinant is one
by the Pfaffian transformation identity. On each paired
eigenblock the original \(L H\) is the same fixed skew
unit block times its **signed** eigenvalue. Consequently
the oriented Pfaffian, measured against any nonzero reference
H with the same L, has sign ratio
\[
         (-1)^{(n_-(H)-n_-(H_{\rm ref}))/2}.
\]
Here \(n_-\) counts ordinary complex eigenvalues with negative
sign. The orientation is fixed by the physical reference
at large positive mass, for which \(n_-=6V\);
charge/normalization factors cancel. This is not an identity
using unsigned singular values.

In temporal gauge, now allow arbitrary seam holonomy R in
the adjoint representation acting on the spatial site/color
space, provided the spatial transports are static and commute
with R there. In links this condition is
\(R_x\operatorname{Ad}(U_i(x))=
\operatorname{Ad}(U_i(x))R_{x+i}\), including real
\(-1\) eigenspaces and no need for fundamental compatibility.
After splitting the unitary site-color R into invariant
eigenspaces, the AP temporal momenta are shifted by their
phases. The same formulas for \(B_p,\Gamma\) hold on each
spin/spatial block with the shifted p. If sin p≠0,
\(B_p+\sin p\,\Gamma\) has balanced positive and negative
inertia: shrink \(B_p\) to zero through the gapped homotopy
\(tB_p+\sin p\,\Gamma\), and \(\Gamma\) has equal two-spin
sign ranks on every color/spatial eigenspace. If sin p=0
and the block is invertible, \(B_p\) itself anticommutes with
\(\Gamma\), giving the same equal inertia by symmetry.
If any block is singular the Pfaffian is exactly zero.
Therefore every invertible such covariantly static field
has \(n_-=6V\), and the original oriented Pfaffian is
nonnegative even when AP is exactly compensated and zero modes
can occur. This argument does not assume that the adjoint
\(-1\) space splits into Abelian charged lines.
We only use the physical domain m>-1 in the conclusion
(large positive normalization and no denominator claim);
the inertia argument itself applies wherever the static
block definition and fixed charge hold.

Thus a negative sign requires leaving this covariantly static
adjoint-compatible class. A noncentral time holonomy alone,
with truly static covariantly compatible spatial transports,
is not a sign witness. No generic time-dependent field sign,
probability of these fields, or tuned clipping margin follows.
