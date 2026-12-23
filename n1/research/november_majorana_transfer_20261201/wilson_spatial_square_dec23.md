# A signed square estimate on an entire spatial Wilson tree

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201. Wilson–Majorana C14
at D01–D03, E10. Li Botao, operator. OpenAI Codex GPT-6 /root,
23 December 2026 UTC. [Target and input](wilson_spatial_sum_target_dec23.md).

## 1. A spatial profile of unbounded support

Take the physical $N^4$ thermal Wilson law of
[products (1)](wilson_critical_products_dec21.md),
blob **a71f928510b93ca042d71b72a31e3ead6c82b118**, with
periodic links and spatial spin, antiperiodic time, negative
Majorana exponent, original charge divisor and signed $Z_1$.
Use $\beta=4/g^2$ with $\beta/\log N$ in a compact positive
interval and real $m\in J\Subset(-1,\infty)$. This includes
the entire critical search interval. No spin comparison is
assumed in this section.

At a single time $t$ choose any rooted tree of spatial
bonds without repeated vertices along a branch, extended to
a spanning tree if needed. Write $P_x$ for the ordered link
product from root $o$ to spatial site $x$ in path order,
so $\operatorname{Ad}(P_x)$ brings the color at $x$ to $o$.
Allow arbitrary real profiles $f_i(x)$ on the spatial sites and
axes $i$, including profiles constant throughout a physical
cell. With the counting norm and a unit real root color $n$ put
$$
 \begin{aligned}
 \|f\|_2^2&=\sum_{\substack{x,i\\{\rm spatial\ sites,\ axes}}}f_i(x)^2,\\
 Y_t&=\sum_{\substack{x,i\\{\rm spatial\ sites,\ axes}}}f_i(x)
            \ n\cdot\operatorname{Ad}(P_x)F_{0i}(t,x)/g .
 \end{aligned}
$$
All four leaves have exactly the signs in
[time (2)](wilson_electric_time_dec22.md).
For some constant independent of the tree, its size, the
profiles and their support, at all sufficiently large cutoffs,
$$
                    \boxed{\langle Y_t^2\rangle\le C_J\|f\|_2^2 .} \tag{1}
$$
The inequality is one-sided. In particular the dot product of
two copies of the full root vector divided by three has the
same upper bound by simultaneous gauge invariance. The proof
will give the subtracted nonnegative term exactly.

## 2. One Haar flow for the two spatial orientations

In temporal gauge on the two adjoining transitions, write
$U$ for the central spatial array and $V_-,V_+$ for the two
neighbors. The links across these two transitions can be
set to identity by site rotations of the neighbors, retaining
the holonomy in the exterior. The real seam can be placed
outside. Equivalently keep the rotations in the two arrays
until after differentiating. Use $X=-{\rm i}n\cdot\sigma/2$
in the Pauli frame, and $X_x=P_x^{-1} X P_x$. On each positive
bond $e=(x,x+i)$ use the change
$$
 \begin{aligned}
 U_e(s)&=\exp(s f_i(x)X_x)\ U_e\ \exp(s f_i(x+i)X_{x+i}),\\
 d_e&=|f_i(x)|+|f_i(x+i)|,\qquad
 \sum_{e\ {\rm spatial\ bonds}} d_e^2\le4\|f\|_2^2 .              \tag{2}
 \end{aligned}
$$
Call its infinitesimal generator on functions $D$. The right
factor has a **plus** sign. On the backward oriented bond the
corresponding change in the inverse is a left multiplication
with a minus sign.

All the $X_x$ stay fixed along (2). Indeed on a tree edge to
a child, the child's generator is exactly the transport of
the parent's. The two factors then combine into one rotation
at the parent of angle parameter $s(f_i(x)+f_i(x+i))$ for
the forward edge, or its negative for the reversed edge.
The new prefix is the old prefix left multiplied by a
rotation about $X$. Induct from the root. The remaining
bonds do not enter the prefixes. The map is a flow, preserving
product Haar. Use triangular Haar changes first on the tree
in parent order and then on the other bonds at fixed tree.
In particular $D$ is skew for spatial Haar at fixed auxiliary
variables. No spatial derivative of the transported direction
appears in $D^2$ along this flow.

Write $q_0(H)=\operatorname{tr}_{\mathbf2}H/2$ and
$H=q_0(H)1-{\rm i}\boldsymbol q(H)\cdot\sigma$. Denote by
$K(U,V)$ the product of $\exp[\beta(q_0(V_eU_e^{-1})-1)]$
over spatial bonds. At a left hit the derivative of $q_0$
is half the component of $\boldsymbol q(V_eU_e^{-1})$
along the local direction. At a right hit it is half that of
$\boldsymbol q(U_e^{-1}V_e)$. This last vector is the negative
of $\boldsymbol q(V_e^{-1}U_e)$, as required at the head.
Reversing time also negates the vector. Consequently
$$
   2\sqrt\beta\,Y_t=
         D\log K(U,V_+)-D\log K(U,V_-) .                            \tag{3}
$$
In (3) the equality uses $g=2/\sqrt\beta$ and the factor
$1/4$ per scaled leaf. It holds before either Haar integration.

## 3. The thermal square

Use the exact [spatial representation (1), §4](wilson_thermal_lift_dec20.md),
blob **0dd9605ab9c1788c4d4d0d6ed35510a37d6f1eb8**.
Let $v$ be the spatial Wilson weight, $w(U,Y)$ its auxiliary
kernel for the Fock density, and $Y$ here the auxiliary spatial
links. Put $\ell=\log(vw)$ and
$$
  W=e^{\ell/2}\widetilde F(Y)^{1/2},\quad
  B=W^\dagger W,\quad G=WK^{1/2}P_{\rm G},\quad T=G^\dagger G .
$$
$W$ maps a function of $U$ to one of $U,Y$ by multiplication.
The first product giving $B$ integrates the auxiliary links.
The projection $P_{\rm G}$ imposes the joint Gauss constraints.
The positive eigenvectors of $T$ in its support are $\psi_j$,
with eigenvalues $\lambda_j$ and thermal probabilities
$w_j=\lambda_j^N/Z_1$. Set $\phi_j=K^{1/2}\psi_j/\sqrt{\lambda_j}$
and $\Phi_j=W\phi_j$. Thus $\|\Phi_j\|=1$. Norms on this
enlarged slice include the full Fock norm and both Haar measures.
Let $\langle D^2\ell\rangle_s$ denote the average of that
multiplication against $\sum_j w_j\|\Phi_j(U,Y)\|_{\rm Fock}^2$.

We have the exact identity
$$
 \begin{aligned}
 4\beta\langle Y_t^2\rangle
   ={}&-4\sum_{j\ {\rm thermal\ states}} w_j\|D\Phi_j\|^2
        -\langle D^2\ell\rangle_s\\
      &-\left\langle D^2\log K(U,V_+)+D^2\log K(U,V_-)\right\rangle .
 \end{aligned}                                                       \tag{4}
$$
To see this, in the square of (3) replace each second
logarithmic power times its kernel by $D^2K-KD^2\log K$.
The mixed term gives $-2(DK_-)(DK_+)$. The derivatives
of the two full kernels at $U$ can be put on the two
halves adjoining $U$ by the kernel product identity. The
site rotations in these products can all be put at the other
ends of the kernels. In particular no derivative is passed
through a Gauss projection acting on a free color.

More explicitly, cut the trace at the two kinetic midpoints
beside $U$. The exterior gives $T^{N-1}$, with invariant
inputs on both sides since the unmarked site integrations
commute with the kinetic halves. The two central halves are
$K^{1/2}$ at their real arguments and the derivative acts
only at $U$, on the side facing $B$. The exterior can be
resolved in the $\psi_j$ basis. This gives for the terms
with differentiated kernels, after restoring the two factors
$\lambda_j^{-1/2}$, the integral at each $j$ of
$$
    e^\ell\left(
       2\operatorname{Re}\langle \widetilde F^{1/2}\phi_j,
                           \widetilde F^{1/2} D^2\phi_j\rangle
                  -2\|\widetilde F^{1/2}D\phi_j\|^2\right).
$$
Here and in the integrand of the next line use just the Fock
inner product. Substituting $\widetilde F^{1/2}\phi_j=
e^{-\ell/2}\Phi_j$ cancels both first-derivative products
and the two $(D\ell)^2$ terms, giving
$$
   2\operatorname{Re}\langle\Phi_j,D^2\Phi_j\rangle
                   -2\|D\Phi_j\|^2-(D^2\ell)\|\Phi_j\|^2.
$$
Use skew adjunction once to get (4). The operations at fixed
cutoff are justified by the smooth kernel of $K^{1/2}$ and
its derivatives from [path §3](wilson_thermal_path_dec20.md).
The differentiated halves are Hilbert–Schmidt, and the other
multiplications are bounded at fixed lattice. The derivatives
in (4) include the scalar factor $w$ of the exact Fock lift.
The calculation would not justify treating the full Fock
density as a commuting scalar when differentiating it directly.

## 4. Both contact estimates

Twice differentiating any magnetic trace in (2) costs at
most $C\sum_{e\in p}d_e^2$ for its four bonds $e$ on the face
$p$, by the product rule and unitarity. Each bond occurs in
four magnetic faces. The auxiliary half trace costs at most
$C d_e^2$ with its fixed coefficient depending only on $J$.
Thus $|D^2\ell|\le C_J\beta\|f\|_2^2$ pointwise and the
spatial term in (4) obeys this bound by positivity.

For the last line of (4) use the signed estimate of products
(1) before summation. For a given bond the second derivative
of the single plaquette half trace **inside** $\log K$ is
a sum of a bounded number of
terms with coefficient sum at most $C d_e^2$. Each uses
one fundamental on each of the two temporal bonds at the
endpoints of $e$ and bounded spatial multiplications on the
two slices, since every $P_x$ is unitary. The two odd sites
are adjacent in the pairing cost, even on a wrap. A root
direction held fixed can be averaged over simultaneous
rotation, or resolved into its three ordinary components.
Products (1) gives an absolute bound $C_J\beta d_e^2$
on this **integrated** term with its factor $\beta$.
Summing (2) proves (1), with the negative square retained
in (4). Neither the estimate nor the identity uses a
Pfaffian inverse.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
