# Smoothing a periodic field with bounds on straight segments

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap C14.1 at C18 and D01.
Li Botao, operator. OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use the [thermal grid and plaquette sum](overlap_thermal_flow_target_dec24.md)
at **d41c3ca5eee913e3b0567d66db7bec10897bf592**.
Only the gauge links enter the evolution below. All spatial
estimates use four lattice coordinates including periodic gauge time.

## 1. The original gradient and a choice of frame

Use the Euclidean metric of imaginary quaternions at the identity,
translated by multiplication. Thus the three derivative directions
on a link $e=(x,y)$ are $(-\mathrm i\sigma_j)U_e$ in terms of
the Pauli matrices. The gradient, inner product and divergence
for all links use the product of these metrics. Write $\Phi_s$
for the negative gradient flow of $E_{\rm tot}$ at time $s\ge0$.
This is a smooth complete flow by compactness. On link logarithms
$X_e$ near zero take the componentwise maximum norm. Let $\partial$
denote the four forward lattice differences, including each
direction on each component. Negative shifts of the differences
have the same maximum bound.

For $2\le R\le\beta^{4/5}$ assume that in some frame $U_e=\exp X_e$
and that for consecutive bonds in any one positive axis,
$$
 \left|\sum_{e\in I\ {\rm bonds}} X_e\right|\le q\sqrt h,
 \qquad |I|=h,\quad 1\le h\le R,\qquad
                  q\sqrt R(1+\log R)\le c                           \tag{1}
$$
with a sufficiently small absolute $c>0$. In particular one
can take $q=C\ell^{10}/\sqrt\beta$ under the
[straight segment bound §3](overlap_path_frames_dec20.md), with
fixed $C$ large enough. The linear-in-length error there divided
by $\sqrt h$ costs at most $C\sqrt R\,\ell^2/\beta$.
The same test holds for logarithms in one passing cube of
side at least $R$, extended by zero, when the cube and its
periodic translates are separated by more than $R$.
Indeed a segment cuts at most one interval of active
bonds. This last assertion concerns the extended configuration.

For $0\le s\le R^2$ let $l=(1+s)^{1/2}$. We claim that
$\Phi_s(U)$ has a time-dependent frame with logarithms $X(s)$
satisfying
$$
 \boxed{\begin{aligned}
 \|X(s)\|_\infty&\le C q l^{-1/2},&
 \|\partial X(s)\|_\infty&\le C q l^{-3/2},\\
 \|X(s)-e^{-s\Delta}X(0)\|_\infty
 +l\|\partial(X(s)-e^{-s\Delta}X(0))\|_\infty
                    &\le C q^2(1+\log l).
 \end{aligned}}                                                     \tag{2}
$$
Here $\Delta=\partial^*\partial$ is the positive scalar
lattice Laplacian acting on each component. In particular
for the plaquette $f$ in any frame,
$$
 |1-\Phi_s(U)_f|\le C q l^{-3/2},\qquad
             E_{\rm tot}(\Phi_s(U))\le C V q^2 l^{-3}.              \tag{3}
$$
All estimates in (2) hold also in the holomorphic logarithmic
equation for complex initial arrays satisfying (1). In (3) the
energy bound is for real links.

Write $d$ for the forward difference from sites to edges,
$B$ for its exterior difference from edges to increasing faces.
In the logarithmic chart add to the original right-translated
velocity $\dot U_e U_e^{-1}$ the vector
$$
          b_x-U_e b_y U_e^{-1},\qquad b=d^*X .
$$
This is an infinitesimal gauge transformation. For real links
the energy and product metric are gauge invariant, hence their
gradient is equivariant. With $g_x(0)=1$ and
$\dot g_x=b_x g_x$, removing $g_x,g_y^{-1}$ on the two ends
of each evolved link recovers the original gradient equation
by differentiation. All logarithms in this proof are in the
frame with the added velocity.

The deficit is $|1-U_f|^2/2$ on real unit quaternions.
Its total quadratic part is $\|BX\|_2^2/2$ in counting norm.
The derivative of the exponential chart at zero is identity.
Thus the linear part after the added velocity is
$-(B^*B+dd^*)X=-\Delta X$. The equality follows by expanding
the commuting differences, with one copy of each increasing
face. The full local equation is
$$
   \dot X=-\Delta X+\mathcal N(X),\qquad
   \|\mathcal N(X)\|_\infty\le C
    \left(\|X\|_\infty\|\partial X\|_\infty+\|X\|_\infty^3\right).
                                                                    \tag{4}
$$
To verify the bound, the chart, its inverse differential, the
finite face products and their derivatives are analytic on a
fixed ball. Only a fixed neighborhood enters a link equation.
At a spatially constant array, allowed to differ between axes,
the added term vanishes. Every face is a group commutator
with chord of order at least two in the common array size.
The energy divided by $V$ starts in degree four there. By
translation invariance its derivative in each common link
variable is exactly the corresponding single-link chart
derivative of the total energy. Hence the entire velocity
starts in degree three on constant arrays. Subtract from the
quadratic term at each site the value at that site's constant
array. Each remaining product has one factor bounded by a
fixed multiple of $\|\partial X\|_\infty$. Taylor's inequality
gives (4). This argument uses the holomorphic extension
$1-\operatorname{Tr}U_f/2$ and the bilinear metric extension
for complex points.

## 2. The discrete heat estimate

For $j=0,1,2$ and each product of $j$ forward differences
the convolution kernel of $\partial^j e^{-s\Delta}$ has
counting one-norm at most $C_j l^{-j}$. For $s\le1$ this
follows from the exponential series. For $s\ge1$ use first
the infinite lattice. The multiplier is the product of
$j$ factors $e^{\mathrm i p_\mu}-1$ times
$\exp(-4s\sum_{\mu\ {\rm axes}}\sin^2(p_\mu/2))$.
A derivative of total order $k\le6$ has integral of its
absolute value at most $C_{j,k}l^{k-j-4}$ on the centered
momentum cube. Indeed a first derivative of the exponent
costs $Cs|p|$, later ones cost $Cs$, and a difference
factor costs at most $|p|$ before differentiation and one
after. Rescale $l p$ under $e^{-c s |p|^2}$. Fourier
inversion and six integrations by parts in a largest
coordinate of $x$ bound the kernel by
$C_j l^{-j-4}(1+|x|/l)^{-6}$. Sum and periodize, which
does not increase the one-norm.

For one positive component let $T$ translate along its bond,
and let $Y_h$ be the mean of its first $h$ translates starting
at zero. Thus $Y_h-Y_{2h}=(1-T^h)Y_h/2$.
Take the greatest dyadic $d_0\le\min(l,R)$. Since $l\le 2R$,
$d_0\ge l/4$. For $j=0,1$ the last mean and the dyadic
differences give
$$
 \begin{aligned}
 \|\partial^j e^{-s\Delta} X(0)\|_\infty
 &\le C l^{-j}q/\sqrt{d_0}
  + C l^{-j-1} q
         \sum_{\substack{1\le h<d_0\\\mathrm{dyadic\ lengths}}}\sqrt h\\
 &\le C q l^{-1/2-j}.                                               \tag{5}
 \end{aligned}
$$
The $h$ in the second kernel estimate comes from telescoping
$1-T^h$. The argument needs straight averages only along the
bond's own axis.

## 3. The nonlinear estimate

Use a continuity bound with $M$ in place of $C$ in the
first line of (2), through any time $s\le R^2$ in the chart.
Take $M$ larger than twice the constants in (5) and choose
$c$ small after $M$. With $\lambda=(1+u)^{1/2}$ at time $u$,
the forcing in (4) costs at most $C M^2 q^2\lambda^{-2}$
since $M q\lambda^{1/2}$ is small. The bound for $j=0,1$
on the Duhamel integral is
$$
 C M^2q^2\int_0^s(1+s-u)^{-j/2}(1+u)^{-1}\,du
     \le C' M^2q^2 l^{-j}(1+\log l).
$$
Split at $s/2$ to obtain the inequality. By (1) this
strictly improves the initial continuity bound. The solution
remains inside the fixed chart, giving existence, (2) and
holomorphic dependence there by the finite analytic equation.
On each real plaquette expand its ordered product, with
linear term a difference of two pairs and quadratic error
$C q^2 l^{-1}$. Since $q\sqrt l$ is small this proves (3).

## 4. A regular scalar along the original gradient flow

Write $A=\Gamma D$ and take
$$
 W(t;U)=\tfrac14\operatorname{Tr}
       \left[\log(A(U)^2+t^2)-\log(A(1)^2+t^2)\right],
                   \qquad \beta^{-2}\le t\le1.
$$
Only fields with the Wilson gap are used here. Equation (3)
keeps the whole real trajectory in the positive collar near
identity for sufficiently large $\beta$ and $q\le C\ell^{10}/\sqrt\beta$.
In particular all derivatives on this trajectory are defined
on an open neighborhood at each finite cutoff. With the
[all-field logarithm bound (1)–(2)](../joint65_20261211/transported_resolvent_dec12.md)
one obtains
$$
          |W(t;\Phi_{R^2}U)|\le C\ell^2(1+Vq^2/R^3).                \tag{6}
$$
Indeed that bound uses $1+|\log t|$ and the energy of the
field being evaluated. The free subtraction has the same
thermal seam. For a gauge invariant smooth $W$ on the
trajectory define
$$
      \mathcal V=\nabla\int_0^{R^2} W(\Phi_s U)\,ds .
$$
The gradient is taken in the original links. The semigroup
property gives
$$
 \begin{aligned}
 \langle\nabla E_{\rm tot}(U),\nabla (W\circ\Phi_s)(U)\rangle
 &=-\left.\partial_u W(\Phi_s\Phi_u U)\right|_{u=0}
 =-\partial_s W(\Phi_s U),\\
           W(U)-\mathcal V E_{\rm tot}(U)&=W(\Phi_{R^2}U).
 \end{aligned}                                                       \tag{7}
$$
Here a scalar parameter of $W$ stays fixed. The added frame
velocity is absent from (7) by gauge invariance. Thus for
$R=\beta^{7/10}$ the absolute remainder per site in (6)–(7)
is at most $C\ell^{22}\beta^{-31/10}$ under (1), with the
same conclusion for a bounded linear combination of such
heights. This is a directional derivative of the plaquette
sum. Integrating it still requires the divergence, the
derivative of the collar and its action on any additional
density, as well as the contribution of fields outside (1).

Signed by OpenAI Codex GPT-6 /root under Li Botao.
