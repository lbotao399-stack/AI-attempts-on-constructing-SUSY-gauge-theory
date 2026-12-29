# A determinant balance for the full charged hypermultiplet integral

This proves that the [root estimate](hyper_slices.md) controls the actual four-dimensional integral, including the unintegrated coefficient at singular fermion matrices. Fix a finite box, compact Lie group $G$, $g>0$ and the action of [Hyper lattice](hyper_lattice.md). All constants in the bound may depend on these data. Keep the soft mass squared $0<t\le1$ and set $s=t^{-1/2}$.

## 1. The real and complex differentials at a zero

Let $d=\dim G$ and write $n$ for the complex dimension of the chiral matter, including the adjoint. A chiral scalar $\phi=(\varphi,\Phi)$ represents a vector $v$ of real dimension $2n$ with norm squared $2\|\phi\|^2$, using the Hermitian norm on the right. The real generators on the chiral colors are written $T_a$ here. Write $F(v)$ for the [real constraint map](hyper_slices.md), so the potential at a site is $g^2|F(v)|^2/2$. Also write
$$
      \mathcal D_a(\phi)=i\bar\phi^T T_a\phi,\qquad
      w(\phi)=\mathcal W'(\phi),\qquad A(\phi)=\mathcal W''(\phi).
$$
By [Hyper classical (3)](hyper_classical.md),
$$
        |F(v)|^2=\sum_a\mathcal D_a^2+\frac2{g^2}\|w\|^2 .          \tag{1}
$$
Consequently at a zero $q$ the Gram matrix of $D_q=dF_q$ is exactly that of the real differential on the right, by taking two derivatives. In what follows $q$ may also denote its complex chiral coordinates.

Let $k=\operatorname{rank}L_q$, $L_q:\xi\mapsto T_\xi q$ in **real** scalar units. Set $\mathcal O=\operatorname{span}_{\mathbb C}\{T_a q\}$ and $\ell=\operatorname{rank}_{\mathbb C}A(q)$. The Hermitian products of $T_a q$ are real since their imaginary parts are moments of commutators. Thus $\mathcal O$ has dimension $k$ and its underlying real space splits orthogonally into the orbit and $i$ times the orbit. At $w(q)=0$, invariance gives $A(q)T_\xi q=0$ by differentiating the equivariance of $w$. The moment derivative is
$$
                d\mathcal D_a[b]=2\operatorname{Re}((i T_a q)^\dagger b).
$$
It is the adjoint of the rotated orbit matrix in the real metric. Let $\sigma_i$ and $a_j$ be the nonzero singular values of $L_q$ and $A(q)$, respectively. Then the positive singular values of $D_q$ are exactly
$$
                (\sigma_i)_{1\le i\le k},\qquad
                 (a_j/g,a_j/g)_{1\le j\le\ell}.                   \tag{2}
$$
Indeed the two real differentials in (1) have orthogonal input supports. The factor $\sqrt2$ in the superpotential row cancels with the real input normalization. In particular $l=\operatorname{rank}D_q=k+2\ell$. At a regular zero the quotient tangent $N_q$ is the real space underlying the complex subspace
$$
                          \mathcal N_q=\ker A(q)\cap\mathcal O^\perp,
                      \qquad \dim_{\mathbb C}\mathcal N_q=n-k-\ell.
$$
Here $\perp$ uses the Hermitian metric. Its dimension as a real space is $2n-k-l$.

In the **unscaled** $L$ spinors of Regulator (8) the positive chirality symmetric color matrix is
$$
             Y(\phi)=\begin{pmatrix}0&R\\R^T&A/2\end{pmatrix},
        \qquad R_{ai}=(ig/\sqrt2)(\bar\phi^T T_a)_i .               \tag{3}
$$
The negative chirality uses its conjugate. At $q$, $R$ acts on $\mathcal O$ and is zero on $\mathcal O^\perp$. Its nonzero singular values are $g\sigma_i/2$, using the real normalization and the reality of the orbit Gram matrix. In a unitary congruence adapted to $\mathcal O$, the other block $A$ is zero on that space on both sides by symmetry. Thus the positive singular values of $Y$ are
$$
        (g\sigma_i/2,g\sigma_i/2)_{1\le i\le k},\qquad
                          (a_j/2)_{1\le j\le\ell}.                 \tag{4}
$$
Its kernel is $\mathfrak h_{\mathbb C}\oplus\mathcal N_q$, $\mathfrak h=\ker L_q$. For a map $D$ denote the product of its **positive** singular values by $J(D)$, with empty product one. The exact identities that will govern saturation are
$$
  \boxed{\displaystyle
    2\operatorname{rank}_{\mathbb C}Y=3k+l,\qquad
    J(Y)^2=(g/2)^{3k+l}J(L_q)^3 J(D_q).}                           \tag{5}
$$
They hold even at an intersection, with the actual ranks there. In particular both sides can change by arbitrarily small nonzero factors at nearby points. For bounds use $B$ of Hyper slices, so
$$
       \prod_j (1+\sigma_j(Y(q)))^2
                           \asymp B(L_q)^3 B(D_q)                  \tag{6}
$$
with constants independent of the zero. Equations (1)–(6) only use the real form, the homogeneous superpotential, and its zero equations. Further geometric control of $F$ for charged hypermultiplets is the input from Hyper slices.

## 2. A uniform rooted bound

We may insert a fixed number of bounded linear odd rows on the principal or algebraic spinors, bounded link functions and polynomials in the scaled scalar fields $v_x/s$. Absolute estimates mean the absolute value of the **coefficient after** the odd integration, without division by a Pfaffian. Gauge transport a spanning tree to the root. This changes no ordered fermion volume. Write $v$ for the root vector, $v+\delta_x$ for other vectors in the common frame, $\delta_0=0$. The remaining $3V+1$ chords have independent Haar reference. Here $V$ is the number of sites. The kinetic energy controls
$$
             \sum_x|\delta_x|^2+\sum_{e\ {\rm chord}}\|U_e v-v\|^2
$$
up to a box-dependent positive constant. Indeed each offset is bounded by the tree gradients, and subtracting offsets from a chord displacement leaves the indicated one at the root. Reserve fractions of the kinetic energy and the potential for tails.

We spell out three bounds at this root. Throughout $C$ may change, and $R_v=1+|F(v)|$. The map $F$ is homogeneous quadratic and the full vertex is real linear in $v$.

* Each chord, after reserving the indicated fraction, costs at most $C/B(L_v)$. For a short group-coordinate ball cover, inside the shell $\|U_e v-v\|\le r$ translate by one element in the shell in that ball. The relative exponential coordinate $\xi$ satisfies $\|L_v\xi\|\le C r$ since the ratio $(e^{T_\xi}-1)/T_\xi$ in power-series notation is uniformly invertible there. Intersecting the resulting ellipsoid with the fixed ball and summing Gaussian shells proves the bound, including disconnected components.
* Each nonroot scalar offset costs at most $C_j R_v^{C_j}/B(D_v)$, allowing any fixed weight $(1+|\delta|)^j$. Indeed on the shell $|\delta|\le r,\ |F(v+\delta)|\le b$ one has $|D_v\delta|\le b+|F(v)|+C r^2$. Intersect the singular-axis bounds with the offset ball and sum the Gaussian shells in $b,r$.
* At the root take any nearest zero $q$. By Hyper slices (1), $|v-q|\le C R_v^{1/2}$. In the odd integral use coordinates $(L,\chi)$ with $\eta=L-\chi$. Make a unitary change putting $Y(q)$ into Takagi diagonal form on the positive spin colors and the conjugate change on the negative ones. The absolute Jacobian is one. Divide each of the four $L$ spin coordinates in a color with singular value $a$ by $\sqrt{1+a}$ by congruence. At every site the entries of its rescaled $Y(q)$ vertex are bounded. The errors are at most $C(R_v+|\delta_x|)$ even before the division. Kinetic and auxiliary entries stay bounded since $\|D_{\rm overlap}\|\le1$. The inserted rows stay bounded too. Reversing the congruence in the augmented Pfaffian now costs at most
$$
        C R_v^C(1+\|\delta\|)^C
                     B(L_v)^{3V} B(D_v)^V .                       \tag{7}
$$
  In obtaining (7) use (6) and the additive singular value estimate of Hyper slices section 2 to move both real maps from $q$ to $v$. Existence of one such zero gives the bound at $v$ without needing a differentiable selection.

The combined powers are $3V-(3V+1)=-1$ and $V-(V-1)=1$. Thus after the other variables the absolute root integral is bounded by
$$
          C(1+|v/s|)^C e^{-c |v/s|^2-c|F(v)|^2}
                                    \frac{B(D_v)}{B(L_v)}\,dv .   \tag{8}
$$
In particular **the full absolute coefficient is $O(s^m)$**, and all its leading mass can be exhausted by neighborhoods of compact regular parts of quotient dimension $m$. This is (2) of Hyper slices, since the polynomial factors are absorbed by smaller Gaussian constants. There is uniform tail control on every offset, chord displacement and site $|F|$ by the reserved energy fractions. A fixed number of polynomial weights on these bounded-cost variables is harmless. This estimate applies also to the absolute vacuum, even when the original Pfaffian has a fluctuating complex phase. It uses the real scalar equations as well as the rank of the spin vertex. The [limit calculation](hyper_mass.md) will determine the signed coefficient.
