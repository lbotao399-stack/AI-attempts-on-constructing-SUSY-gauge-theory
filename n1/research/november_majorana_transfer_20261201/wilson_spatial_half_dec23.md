# Complex displacements on a spatial tree with different source colors

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201, Wilson–Majorana
C14 and C18 at D02–D04. Human operator Li Botao. OpenAI Codex
GPT-6 /root, 23 December UTC. [Task](wilson_spatial_sum_target_dec23.md).
Keep the [square §§1–3](wilson_spatial_square_dec23.md)
and the normalization and coherent spatial lift used there.

## 1. Two domains of the estimate

Take $N=36b^2$, $b=3^j$, $a=(36b)^{-1}$, $\beta=4/g^2=4\log N$
and $|m|\le1/2592$. Keep the original signed thermal integral
with negative exponent and charge divisor, periodic gauge
and spatial spin and antiperiodic time. Use the following
domains for complex displacements.

1. On the cube suppose
   $Z_1^{-1}\int|p_1|\,d\mu_{\rm g}\le A$, with fixed $A\ge1$,
   where $p_1$ is the oriented Majorana coefficient and
   $d\mu_{\rm g}$ the Wilson gauge weight times product Haar.
   This holds with $A=1$ for $m\ge0$ and with $A=2$ eventually for
   [the negative interval (1)–(2)](wilson_orbit_signed_dec22.md).
   Use arbitrary spatial forests and all spatial axes.
2. Use [the cylinder (1)](wilson_cylinder_transport_dec22.md),
   blob **3ef4e8aff63e638617b7dfaf1e1bb391ecbdc22f**, including
   the long direction $x$, at **every** mass in the cap and put
   $A=2$. Use that same domain on a cube whenever $Z_2/Z_1\le2$
   with the extra antiperiodic sign in $x$. The marked bonds are
   transverse to $x$. Use a forest of trees inside the individual
   $x$ slices, with no $x$ bonds in their prefixes. There can
   be one distinct root on each of arbitrarily many layers.
   No comparison to the absolute Pfaffian is made in this domain.

## 2. The spatial substitution

Use a real adjoint covector $f_i(y)$ in its tree root frame on every
site and spatial axis of a slice, using the adjoint metric for
its generator. The covectors need not be parallel. With the
notation of square §2 use
$$
 \begin{aligned}
 X_{y,i}&=P_y^{-1}(-{\rm i} f_i(y)\cdot\sigma/2)P_y,\\
 (F_z U)_e&=\exp(zX_{y,i})U_e\exp(zX_{y+i,i}),\qquad e=(y,y+i),\\
 d_e&=|f_i(y)|+|f_i(y+i)|,\quad
                  \sum_{e\ {\rm bonds}}d_e^2\le4\|f\|_2^2 .
 \end{aligned}                                                       \tag{1}
$$
Here $F_z$ denotes only this substitution. At a tree edge to
a child combine the two rotations at the parent, in the given
order for a forward move, and reverse and negate them for a
backward move. The resulting left multiplier of the directed
edge depends only on the old prefix to its parent. Hence
$F_c$ for real $c$ preserves product Haar and is invertible,
by recursion on the tree followed by the remaining bonds.
In general these substitutions are **not a one-parameter
group**.

For $z=c+{\rm i}u$ with $c,u$ real, at $U'=F_c U$ one has
$$
       (F_z U)_e=e^{{\rm i}u X_{y,i}(U)} U'_e
                              e^{{\rm i}u X_{y+i,i}(U)} .           \tag{2}
$$
Each generator in (2) uses $U=F_c^{-1}U'$. This identity
uses the same generator on each individual side of a bond.
It allows arbitrary dependence of these directions on the
real links. In domain 2 the $x$ links did not move and the
inverse on each transverse slice depends only on that slice.

## 3. A finite set of permitted charges

On a kinetic cut let $P$ project on states invariant outside
a set $I$ of sites and with doubled spins at sites in $I$
at most $k$, a nonnegative integer. Take the simultaneous
unitary action of site rotations on the spatial links and
Fock space. Write $C_l=l(l+2)/4$ for the spin $l/2$ Casimir.
For $\tau>0$ use the probability heat density on $SU(2)$
with respect to probability Haar,
$$
 h_\tau(g)=\sum_{\substack{l\ge0\\{\rm doubled\ spins}}}
        (l+1)e^{-\tau C_l}\chi_l(g),\qquad H_1=h_1(1).
$$
Here $\chi_l$ is the spin $l/2$ character. The series and
all spatial derivatives converge uniformly at fixed positive
time. The multiplier follows by matrix orthogonality. Its
positivity as a density follows also by applying the heat
maximum principle to smooth nonnegative data with the
bi-invariant Laplacian of eigenvalue $-C_l$. The trivial
coefficient is one and convolution adds times.

Let $\mathcal H$ integrate site rotations with independent
densities $h_{1/N}$ on $I$ and Haar elsewhere. On a permitted
list its eigenvalue is at least $e^{-C_k|I|/N}$, and on
every other list it is nonnegative. Thus
$$
               0\le P\le e^{C_k|I|/N}\mathcal H .
$$
Use this inequality **only in the norm calculation**.
Estimating truncated character sums separately at every
transition would pay their dimension cost $N$ times.

Let $W$ be the full auxiliary multiplication of square §3,
and $C_z$ mean evaluation at $F_z U$, acting on **both**
the spatial argument of $W$ and that of the input following
it. Its action is needed only on the image of $W K^{1/2}$.
With Schatten norms and $\max_e |u| d_e\le1$ we claim
$$
  \boxed{\displaystyle
 \|C_z W K^{1/2}P\|_{2N}
      \le \big((H_1 e^{C_k})^{|I|} A Z_1\big)^{1/(2N)}
          \exp\!\left(C_J\beta u^2\sum_{e\ {\rm bonds}} d_e^2\right).
 }                                                                  \tag{3}
$$
In particular there is **no** real-displacement cost in (3).
No independent copy of the original fermion integral occurs.

## 4. Proof of (3)

The real change $U'=F_c U$ is unitary on the output before
any projection there. Keep the auxiliary links fixed. By
(2) the continued scalar square root in $W$ divided by
the one at $U'$ has modulus at most
$\exp(C_J\beta u^2\sum_e d_e^2)$. Indeed the first derivative
of the real part of the log vanishes on the imaginary ray,
and a second derivative of a plaquette costs at most a
constant times the four $d_e^2$ added together, by the product
rule with at most eight rotations. This is the calculation
of [spatial lift (5)](wilson_thermal_lift_dec20.md) with
two rotations instead of one per link. The auxiliary kernel
works identically. The Fock factor in $W$ has not moved.
Factor off this bounded scalar. We must bound the $2N$ norm
of the half with $W(U',Y)$ real and $K^{1/2}$ evaluated at
the array (2).

Call this operator **without** $P$ on the right $H$. By
eigenvalue monotonicity for compact positive operators,
$
 \|HP\|_{2N}^{2N}=\operatorname{Tr}(HPH^\dagger)^N
 \le e^{C_k|I|}\operatorname{Tr}(H\mathcal H H^\dagger)^N.
$
By [adjacent halves §§1–2](wilson_holonomy_halves_dec20.md),
blob **2874f7bb66d4e43911922641c0cf020a94342e8f**, the two
kinetic halves combine by
$K^{1/2}\mathcal H K^{1/2}=K\mathcal H$ by equivariance.
The two real arrays on a transition are continued as in (2)
with opposite signs of $u$ in their respective arguments.
The dagger thus uses the conjugate continuation of the real
kernel. This follows first by the kernel identity at two
independent real parameters and then by continuation in
both. At fixed lattice, uniform convergence on compact
complex sets with all derivatives follows from the
one-link factorial bounds of [path §3](wilson_thermal_path_dec20.md).
Each evaluation can be made with the directions at the
two real arrays fixed. The rotation average has not been commuted
through a continued change.

Restore its site rotations as temporal links. At every
replica time the real spatial factor is $W^\dagger W=B$.
The coherent trace is therefore the original signed integral
with the above heat densities and the altered kinetic
ratios. The real part of the first-order term in each log
ratio is zero as before. The second derivative includes
the two sides of both real arrays. Thus the product of
ratios has modulus at most
$$
              \exp(C\beta N u^2\sum_{e\ {\rm bonds}}d_e^2).
$$
There is just one fixed spatial substitution repeated around
this auxiliary trace.

In domain 1 take the absolute Pfaffian and the last ratio
bound. The remaining real absolute measure is invariant
under independent site rotations at all times. Average the
remaining heat product by these rotations. At each spatial
site in $I$ the successive Haar integrations give
$$
 \int\prod_{t\ {\rm cyclic\ times}}
     h_{1/N}(r_t V_t r_{t+1}^{-1})\prod_t dr_t
                  =h_1(V_0\cdots V_{N-1})\le H_1 ,                 \tag{4}
$$
where $V_t$ are its temporal links and $r_N=r_0$. The last
rotation gives only conjugation. This costs $H_1^{|I|}$ once.

In domain 2 transfer instead in $x$. The scalar ratio from
$W$ can cross slices and was already bounded globally.
Every remaining kinetic ratio is a scalar function **on one transverse
slice** since (2) uses only that slice. So is each corresponding
product of heat densities on its temporal links. Restore
the Gauss projections on the $x$ cuts and the periodic
fermion parity seam of norm one. The real transfer restricts
to invariant vectors. Between two invariant inputs replace
each scalar multiplication by its average over that slice's
independent site rotations. Indeed the real spatial halves
intertwine the rotations, including their Fock actions.
The norm of the compressed multiplication is bounded by
the supremum of the modulus of this average. Take the ratio
bound **inside that average**, with its own slice's bond
sum. All heat weights are nonnegative, so (4), now internal
to that same slice, gives the factor $H_1$ per marked column.
Their product is $H_1^{|I|}$. Without averaging first a
supremum of the short-time densities would not suffice.

Schatten Hölder around $x$ with the length of that circle
as exponent on each real full step costs $Z_2$ by
[adjacent halves §1](wilson_holonomy_halves_dec20.md) and
[cylinder §1](wilson_cylinder_transport_dec22.md). Thus in
either domain the real trace with weights and ratios is
bounded in modulus by
$$
        H_1^{|I|}\, A Z_1\,
        \exp(C\beta N u^2\sum_{e\ {\rm bonds}}d_e^2).
$$
Taking the $2N$th root and restoring the spatial scalar
gives (3). The argument does not identify a signed integral
with its absolute value in domain 2.

## 5. Bounded total charge on arbitrarily many columns

Instead impose $\sum_{y\in I}l_y\le k$ and invariance outside
$I$, calling this projection $P_{\le k}$. For any $\rho\ge1$
use $h_{\rho/N}$ on the same sites. The sum of the Casimirs
is at most $C_k$ on the permitted lists since
$C_{l+l'}-C_l-C_{l'}=ll'/2$. In (4) one now gets $h_\rho$.
Consequently (3) holds with $P_{\le k}$ and the replacement
$$
       (H_1e^{C_k})^{|I|}
       \quad\longmapsto\quad
       e^{\rho C_k} h_\rho(1)^{|I|}
       \le e^{C_k+H_1}(1+|I|)^{4C_k/3},                            \tag{5}
$$
where the inequality chooses $\rho=1+(4/3)\log(1+|I|)$.
Indeed $h_\rho(1)-1\le(H_1-1)e^{-3(\rho-1)/4}$ from the
first nontrivial Casimir. The logarithmic cost of (5)
still occurs divided by $2N$ in the norm. For degree
bounded independently of $N$ this permits an arbitrary
polynomial number of possible charge locations in a
physical time interval.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
