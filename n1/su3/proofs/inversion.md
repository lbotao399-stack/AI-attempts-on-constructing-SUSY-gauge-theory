# From one tensor to all singlets, including the odd cubic

OpenAI Codex, 2027-01-01. This is a sufficient criterion
for exact translations and the intrinsic rotation action
on the separated, centered quotient. We use
[onecontact §3](onecontact.md), [nulls §3](nulls.md)
and [wick (6)](wick.md).

An argument generating fields by repeated products of
the six bilinears and the 24 curvature-spinors would
miss a whole symmetry sector. All 30 are fixed by
$X\mapsto-X^t$ on colour, whereas $d_{abc}$ changes
sign. For example the symmetric cubic of one fixed
curvature component has a nonzero free reflected norm
and is in the other sector. This example persists in
the physical quotient by the dimension and normalization
argument of nulls. We will use the simultaneous reversal
of all **coordinates**, a proper signed rotation which
acts within both colour sectors.

## 1. The two tests on the tensor

Suppose $\Theta$ is a symmetric conserved tensor of
top four with its usual signed rotation law, and use
$p,m,\Sigma$ of onecontact. For $A$ skew write $m_A$
for the shell on $(Ax)_\nu\Theta_{\mu\nu}$. Use the
following hypotheses, both on this one tensor.

1. On $\Theta(v,w)$ with constant vector labels $v,w$
the angular shell gives
\[
 (Ax)\cdot\partial\Theta(v,w)+\Theta(Av,w)+\Theta(v,Aw).
                                                               \tag{1}
\]
2. In the interior normalization of short §1 and wick
(5), at center zero, the coefficients of $\Theta$ modulo
numbers and equations converge to a free tensor whose
shell on Wick polynomials gives ordinary translations
and rotations, with the same signs as (1).

The second test uses no power of $a_q$ on the integrated
tensor since its dimension is four. It suffices to use
any unbounded sequence of interior levels. We work first
modulo scalars. A scalar on an enclosed field has zero
shell since the empty inner shell pairs to zero by
conservation. In (1) a constant tensor has zero integrated
translation and angular currents, by integration by parts
and symmetry. All identities of single fields may be tested
beside completed exterior words by nulls §3.

## 2. Brackets before identifying translations

Use linear operators on field labels, so $A$ takes
$e_\rho$ to $e_\sigma$ for the generator in onecontact (4).
Write $D_v$ for actual distributional differentiation,
$D_v O(g)=-O(\partial_v g)$. Write $p_v=p\cdot v$ and
$m_b$ for the stress shell with multiplier $b(x)=v+Bx$,
$B$ skew. Nested plateaux give
\[
 [m_A,m_b]=m_{Ab-BAx},\quad [m_A,D_v]=p_{Av},
 \qquad [D_u,p_v]=0.                                            \tag{2}
\]
Here only $m_A$ denotes a linear multiplier $Ax$ on
the left. Indeed take the difference between placing
the first shell outside the second and inside it. In
the difference the first encloses only the support of
the second current. This follows by subtracting its
two plateau functions, then splitting the support of
the second test into small balls if necessary. Insert
(1) there. Writing $h=\nabla f$, the two index terms
are $\Theta(Ah,b)+\Theta(h,Ab)$. Integrating the orbital
derivative by parts gives
$-\Theta((Ax)\cdot\nabla h,b)-\Theta(h,BAx)$.
Since $(Ax)\cdot\nabla h=\nabla((Ax)\cdot h)+Ah$,
the first index term cancels and the gradient gives
zero by conservation of $\Theta_{\mu\nu}b_\nu$ on
the annulus. This proves the first formula for constant
and linear multipliers. For the second, apply (4) of
onecontact on $-\partial_v g$ and compare with the
action of $D_v$ on the output labels holding the test
multipliers fixed. The sole extra term differentiates
$Ax$. The last formula uses the same plateau at every
nearby support. These calculations on separated shells
are unchanged by taking the connected difference against
the exterior. A number in an intermediate field times
an empty shell contributes zero.

Jacobi applied to $[D_u,p_v]=0$ gives
$[p_{Au},p_v]=0$. Hence all translations $p$ commute.
Put $X_v=D_v-p_v$. Then
\[
     [m_A,X_v]=0,\qquad [\Sigma_A,X_v]=0                           \tag{3}
\]
because the orbital term of $m_A$ in (4) uses $p$, which
commutes with $X$, at fixed test multipliers. The second
identity intertwines the intrinsic maps at tops $w$
and $w+1$. Derivatives and all shell maps agree on
inclusions by separated testing.

## 3. Uniform comparison of intrinsic actions

Choose in each enlarged free space a complement $H_w$
to $\mathcal N^0$, invariant under the lifted signed
rotations, by a finite group average. At all sufficiently
large selected $q$ use
\[
 I_{w,q}:H_w\longrightarrow\mathcal Q_w,\qquad
    u\longmapsto [a_r^{-4}\mathcal L_{q,r}^{-1} B_q E_q u].
\]
This is an isomorphism by convergence of the null planes.
It intertwines the signed rotations exactly by equivariance
of the lift, integration, Wick change and quotients. Let
$D^0_v$ and $\Sigma^0_A$ be the ordinary free actions,
on these complements by projection along $\mathcal N^0$.
We have
\[
 a_q I_{w+1,q}^{-1}p_v I_{w,q}\longrightarrow D_v^0,\qquad
 I_{w,q}^{-1}\Sigma_A I_{w,q}\longrightarrow \Sigma^0_A .           \tag{4}
\]
Indeed choose finitely many compact separated detecting
tests giving a nonsingular square matrix on the output
free space. Each row can have its own input profile and
spectator word. Such rows exist by the definition of
$\mathcal N^0$, and the corresponding matrices with
$I_{w',q}$ on the outputs converge by wick (6).
Scale all the supports by $a_q$ and use a fixed annulus
in these units separating the active support from its
spectators, with a smooth plateau adapted to each row.
The shell for $p_v$ costs $a_q^{-1}$ for its test
derivative, canceled in (4). Use hypothesis 2 and
wick (6) on all three separated groups. The right sides
of the detecting systems thus converge to the corresponding
free translation tests. For $\Sigma$ subtract the $p$
shell on the profile multiplied by $Ax$ inside the
active support from the angular shell. In both terms
the coordinate cancels the derivative cost, and the same
argument gives the second limit. This proof needs no
control on the condition numbers of $I_{w,q}$ in fixed
physical units.

## 4. Inversion and integration

Take $A_{ij}e_i=e_j$, $A_{ij}e_j=-e_i$ and zero on
the complement. Denote by $H$ the lifted signed rotation
$\exp(\pi A_{12})\exp(\pi A_{34})$, with lifts along
these paths. It covers $-1$ on vectors. Use invariant
norms on the free complements and denote the exact action
of $H$ there by $U_w$. By (4) the product $T_{w,q}$ of
the two exponentials of the conjugated intrinsic matrices
converges to $U_w$. Indeed a free vector index transforms
by the indicated planes and a spinor component by
$\gamma_i\gamma_j/2$ infinitesimally. On the full spinor
the product is $\gamma_1\gamma_2\gamma_3\gamma_4$,
also the specified lift on derivative and tensor products.
There is no choice of unrelated lifts at neighboring tops.

Write $Z_q=I_{w+1,q}^{-1} X_v I_{w,q}$. By (3)
$T_{w+1,q} Z_q=Z_q T_{w,q}$. But by the **exact**
signed symmetry $U_{w+1} Z_q=-Z_q U_w$ since $Hv=-v$.
Consequently
\[
 2\|Z_q\|\le(\|T_{w+1,q}-U_{w+1}\|+\|T_{w,q}-U_w\|)\|Z_q\|.
\]
For all sufficiently large $q$ this forces $Z_q=0$.
Thus $p=D$ on every field, including fields that never
pair with any word made of the 30 lowest ones. No rate
on (4), bound on $Z_q$ or irreducibility assumption is
needed.

Finally the first identity of (2) for two linear multipliers
gives $[\Sigma_A,\Sigma_B]=\Sigma_{[A,B]}$ on subtracting
the orbital action. Explicitly, now the latter acts on
profiles by $-(Ax)\cdot\nabla$, with bracket the same
operator for $[A,B]$, and commutes with constant matrices.
Integrate the finite-dimensional Lie algebra actions on
the simply connected $\operatorname{Spin}(4)$. In the
coordinates of (4) the group matrices converge uniformly
to the free ones, since the compact group is covered by
bounded products of exponentials in a fixed basis. Averaging
$D_q(u)D^0(u)^{-1}$ against normalized Haar measure gives
an intertwiner tending to the identity and hence invertible.
For each exact signed lift $h$, conjugating $D_q(u)$ by
the signed action $U(h)$ gives $D_q(huh^{-1})$ by shell
covariance. The analogous free identity implies that the
averaged intertwiner commutes with $U(h)$. Hence
$D_q(h)=U(h)$ exactly, including the central sign. The
actions respect all inclusions by uniqueness of integration.
Reflections acting covariantly on the stress and commuting
internal symmetries intertwine the group actions by
the infinitesimal identities. This is an assertion on
single fields. In a completed product, diagonal terms
still have to be treated.
