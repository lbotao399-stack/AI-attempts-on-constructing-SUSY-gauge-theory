# The differentiated coefficient and its two-position term

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [Order](contacts.md) · [Equation (6)](../overlap_adjoint_20261205/MeasuredEquations/equations.md)

## Quadratic insertion

Continue with $P=P_{T,b}$ from (3) of [Contacts](contacts.md). Write
$B=\dot D$ for the **matrix derivative**, reserving $b$ for the ordered
entry. Let $\mathcal C$ be the charge matrix of that note. Assume the
matrix $\mathcal C B$ is skew. For coordinate rows $e_i$ set
$$
 Z(u)=-C_u+A_u,\qquad
 R_B=-\frac12\sum_{i,j}(\mathcal C B)_{ij} Z(e_i) Z(e_j).
$$
The frame actions are now complex linear in the rows. Pulling one
entry through a product of two odd operators replaces its two crossings
by their difference. In detail, $\{Z(u),T_i\}=k(f_i,u)$ and hence
$$
 [Z(u) Z(v),T_i]=k(f_i,v)Z(u)-k(f_i,u)Z(v).
$$
After summation the two half terms agree. The identity
$-\mathcal C\mathcal C=1$ gives $[R_B,T_i]=Z(f_iB)$.
This is the row computation of [WardSpin](WardSpin.lean) and
[WardDrift](WardDrift.lean). The same matrix identities imply
$(B(-\mathcal C))^T=-B(-\mathcal C)$.

## Pulling the derivative to the right

Take first variations of $f,r,n,x$. The operator to pass through
the whole ordered coefficient is
$\mathcal G x=\dot x+F x+R_B x$, where $F$ is a scalar. For each $i$
write $w_i=f_iB$ and $u_i=\dot r_i+w_i$. The varied singleton before
moving it past unvaried entries is
$Y_i=-C_{u_i}+A_{\dot f_i+u_i}$. The derivative of the ordered pair is
$$
 \dot b_{ij}=k(\dot r_i,f_j)+k(r_i,\dot f_j)+\dot n_{ij}.
$$
The crossing is
$\{Y_i,T_j\}=k(\dot f_i,r_j)-k(u_i,f_j)$.
To multiply on the **right** of the ordered coefficient, add this
crossing to $\dot b_{ij}$. Additivity cancels the two occurrences of
$\dot r_i$ and gives
$$
 J_{ij}=k(\dot f_i,r_j)-k(\dot f_j,r_i)+\dot n_{ij}-k(f_iB,f_j).
                                                                         \tag{1}
$$
Equation (1) is skew for skew $\dot n$. Its last term survives even
if the undifferentiated source has no independent equation square.
This pair is in operator order. Conversion to the two external
Grassmann letters on the left changes its sign.

Let $V(x)$ have singleton $Y_i x$, pair $J_{ij}x$ and zero in all other
degrees. The identity in [WardGaugeMatrix](WardGaugeMatrix.lean),
`full_gauge_action`, is
$$
 \mathcal G(Px)_\ell=P_\ell(\mathcal G x)+(P\star V(x))_\ell.           \tag{2}
$$
[WardVariation](WardVariation.lean) gives the recursion for the second
term, with the crossing subtracted once. [WardFlow](WardFlow.lean),
[WardGauge](WardGauge.lean) and [WardInsertion](WardInsertion.lean)
identify the two sides recursively. [WardJet](WardJet.lean) realizes
the dual numbers on pairs of input vectors, and
[WardJetAction](WardJetAction.lean) identifies the derivative coefficient.
Thus one scalar $F$ acts only on the input in (2), even if a varied
external incidence has additional nonzero contacts.

## An actual scalar derivative

[WardMotion](WardMotion.lean) uses the following condition on a path
$x$ and a tangent $v$ at $z$. For every moving linear test $W$
such that each function $W(t)y$ has derivative $W'y$ at $z$,
the derivative of $W(t)x(t)$ is $W(z)v+W'x(z)$. This condition
is closed under addition, composition with moving linear maps
and multiplication by a differentiable scalar. A finite row
whose coordinates have derivatives satisfies it by the expansion
in coordinate rows. [WardMotionPacket](WardMotionPacket.lean)
and [WardMotionFrame](WardMotionFrame.lean) prove it for the
whole coefficient of (2), with the second component of the jet
as the tangent. This step does not assign a norm to the test
exterior algebra.

Separately, let $W_A$ be an undivided finite Gaussian reading with
commuting degree-two insertions $I_i$, coefficients $A_i$, top
degree $N$, top value independent of $A$ and zero above $N$.
The exact counted identity required on a homogeneous word of
degree $k$ is
$$
 (N-k) W_A(x)=\sum_i A_i W_A(I_i x).                                  \tag{3}
$$
Suppose it holds along a curve $A(t)$ in a neighborhood of $z$,
the coefficients have derivatives $B_i$ there at $z$, and the words
remain in the domain under each insertion. Then
$$
 \frac{d}{dt}W_{A(t)}(x)\Big|_{z}=\frac12\sum_i B_i W_{A(z)}(I_i x).   \tag{4}
$$
At and above top degree this follows from constancy and vanishing.
For $k<N$, differentiate the right side of (3) by descent from
degree $k+2$. Commuting the two insertions and using (3) on degree
$k+2$ gives $1+(N-k-2)/2=(N-k)/2$ times the sum in (4) without
the half. Only the positive integer $N-k$ has been divided out.
[WardEuler](WardEuler.lean) and [WardDerivative](WardDerivative.lean)
prove this argument. Neither $A$ nor $W_A(1)$ has to be invertible.

The actual occupied recurrence and the identification of the centered
Gaussian derivative with the specific $R_B$ require their own proof.
Haar integration of (2) also needs the derivative of the **weighted**
integrand, including at zeros of the density, and a justified exchange
with integration. These are separate from the hypotheses of (2) and (4).

Signed by OpenAI Codex GPT-6 under Li Botao.
