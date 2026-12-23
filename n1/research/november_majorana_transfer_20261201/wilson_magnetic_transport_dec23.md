# Transporting a low-energy Wilson column through a spatial path

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201, Wilson–Majorana C14
and C18 at D01–D04. Li Botao, operator. OpenAI Codex GPT-6 /root,
23 December UTC. [Target](wilson_magnetic_time_target_dec23.md).

## 1. A bound growing linearly in distance in the energy norm

Use the physical thermal law and the spatially centered
positive transfer $T'=B^{1/2}KB^{1/2}$ of
[electric energy §§1–2](wilson_electric_energy_dec22.md).
Take $h=1/\beta$, $\beta=4/g^2=4\log N$, $N=36b^2$,
$b=3^j$, $a=(36b)^{-1}$ and $|m|\le1/2592$. Use the cube
when $Z_2/Z_1\le2$ or [the long cylinders §1](wilson_electric_cylinder_dec23.md)
throughout the cap. The physical vacuum $Z_1$ has periodic
links and spatial spin and antiperiodic time. The spin
partner $Z_2$ adds an antiperiodic sign in $x$. Keep the
negative Majorana exponent and charge divisor. On a cylinder
always restrict to invariants outside a polynomial number of
reachable sites as in that §1, enlarging this set as needed.
Call this the full transfer below. It acts trivially on any
additional fixed-dimensional spectator tensor. Its neutral
part is $\Lambda$ with eigenvalues $\lambda_j$ and weights
$w_j=\lambda_j^N/Z_1$. For an output eigenvalue $\mu_i$
of $T'$ put $r=\mu_i/\lambda_j$. Use the weighted columns
of electric energy with scalar product $\langle\, ,\,\rangle_w$
and $\mathcal R M=T'M\Lambda^{-1}$. Use columns with
$$
              \|M\Lambda^s\|_{N/s}\le N^p Z_1^{s/N},
                     \qquad 0\le s\le C\sqrt N                       \tag{1}
$$
for fixed $C,p$, using operator norm at $s=0$.

Put $\mathcal D(M)=\langle M,(1-\mathcal R)M\rangle_w$.
It may be negative. For every fixed length $d\ge1$, let
$O$ be adjoint parallel transport in either orientation on
a spatial path of $d$ bonds, acting unitarily on a free
adjoint component of the column. For an absolute $C_1$
independent of the length and path,
$$
 \boxed{\displaystyle
        \mathcal D(O M)
         \le C_1\big(\mathcal D(M)+d^2 h\|M\|_w^2\big)
                               +\mathfrak e_N .}                   \tag{2}
$$
Here and below $\mathfrak e_N$ denotes an absolute error
bounded by $C_A N^{-A}$ for every fixed $A>0$. Its constants
can depend on the fixed path, the order and (1). The limit
in $N$ always precedes a limit in $d$. Repeated bonds are
allowed. Iterating a fixed constant in a one-bond estimate
would not give (2).

For (1) the part of the form with $r>1+N^{-3/4}$ costs
$\mathfrak e_N$ by [intervals (1)–(2)](wilson_electric_intervals_dec23.md)
and the full trace bound. Thus for large $N$,
$$
       \mathcal D(M)\ge -N^{-3/4}\|M\|_w^2-\mathfrak e_N.           \tag{3}
$$
For an output with one adjoint at any site the same tail
estimate applies already at $r>1-\kappa h$ with $\kappa>0$
sufficiently small. Bounded link multiplications, fixed
tensor maps and the added indices of a fixed irreducible
representation preserve (1) after increasing its constants.

## 2. A single bond in an arbitrary spin

Use one positive bond with coordinate $U$. For any positive
integer $s'$ write $\rho_{s'}$ for the spin $s'/2$ representation,
$S_\alpha$ for its three Hermitian angular momenta and
$C_{s'}=s'(s'+2)/4$. Let $A_{s'}$ multiply the new tensor
component by $\rho_{s'}(U)$. A reversed bond uses $U^{-1}$
and the same proof in this inverse coordinate. On a matrix
coefficient of doubled spin $l$ in the bond variable let
$J_\alpha$ be the angular momenta on its right index in
the convention that $\rho_l(V)\rho_l(W)=\rho_l(VW)$.
Thus multiplication of the argument on the right acts on
the column of coefficient amplitudes by $\rho_l(W)$.
Put $n=l+1$ and $\theta_l=\operatorname{arsinh}(nh)/n$.
After dividing by the positive one-bond convolution
multiplier on $l$, the operator $A_{s'}^\dagger K A_{s'}$
relative to $K$ has eigenvalues
$$
        I_{n+k}(\beta)/I_n(\beta)
                \qquad (l+k\ \text{in }l\otimes s') .
$$
Indeed with the input variable $UW$ and output $U$, the
two representations of $W$ are exactly the coupled spin
action on the right index and the new tensor. The other
bonds stay unchanged. The modified kernel therefore
commutes with $K$. This is the untraced version of
[static pairs (1)](wilson_static_pairs_dec19.md), with
$I_n$ the modified Bessel function. In each summand put
$J\cdot S$ for contraction using the generator metric.
Then
$$
 2 n k+k^2=4 C_{s'}+8 J\cdot S .
$$
By the adjacent log inequalities of static pairs §2 and
$e^v\ge1+v$,
$$
 \begin{aligned}
  I_{n+k}/I_n
   &\ge1-k\operatorname{arsinh}(nh)-h(s'^2+s')/2\\
   &\ge1-4\theta_l J\cdot S-h(s'^2+2s') .                         \tag{4}
 \end{aligned}
$$
Here $0<\theta_l\le h$, the contribution of $k^2$ is
nonnegative and $2C_{s'}+(s'^2+s')/2=s'^2+3s'/2$.

For a column $v$ into the full space write
$$
       \widehat v=K^{1/2} B^{1/2}v\Lambda^{-1/2},
       \qquad
       \|\widehat v\|_w^2=\|v\|_w^2-\mathcal D(v).
$$
All expressions can first be tested on single input
eigenvectors and then summed. The form with an extra bond
spin is finite by (1) and the full trace. In particular
the current form below is finite by (4) on the two
polarizations, or by the positive convolution and its
corresponding spin blocks. Since $A_{s'}$ commutes with
$B^{1/2}$, (4) gives
$$
 \mathcal D(A_{s'}v)
 \le \mathcal D(v)+h(s'^2+2s')\|\widehat v\|_w^2
          +4\langle\widehat v,\theta_l J\cdot S\,\widehat v\rangle_w .
                                                                    \tag{5}
$$

## 3. Test both polarizations before using the adjoint

For any component column $v$ append a constant unit vector
of spin $s'/2$ polarized at the highest or lowest weight of
$S_\alpha$. Its other two mean spin components vanish.
Apply (3),(5) to both choices. With an absolute constant $C_2$,
$$
 \left|\langle\widehat v,\theta_l J_\alpha\widehat v\rangle_w\right|
 \le \frac{\mathcal D(v)}{2s'}+
                   C_2 s'h\|v\|_w^2+\mathfrak e_N .                \tag{6}
$$
Here (3) also bounds $\|\widehat v\|_w^2$ by
$2\|v\|_w^2+\mathfrak e_N$. More explicitly (6) can be
proved on each input by (4) in each $l$ and then summed.
Absolute convergence of the angular sums follows by using
the two magnetic spin choices on each $l$ separately in
(4) with the positive multiplier norms as upper bounds
on the two possible signs. The norms summed in $l$ are
finite by (1). This reasoning never asserts (3) for an
individual $l$ or an individual input.

Now take $v$ with an adjoint component. In (5) for $s'=2$
each of its three spin matrices can be diagonalized separately.
The absolute value of that current term is at most a constant
times the sum of the absolute values in (6) for the three
sets of component columns in those fixed bases. In each basis
the energies sum to $\mathcal D(v)$ and the squared norms
sum to $\|v\|_w^2$. Use the same auxiliary $s'\ge1$ in
(6) for all these columns. We obtain
$$
 \mathcal D(A_2 v)
 \le (1+C_3/s')\,\mathcal D(v)
                   +C_3 s'h\|v\|_w^2+\mathfrak e_N
$$
for an absolute $C_3$. Taking $s'=d$ and iterating through
the path proves (2) by $(1+C_3/d)^d\le e^{C_3}$, unitarity
and (3) for a possible negative input. The argument uses
positive transfer and permits arbitrary intermediate
site representations. No absolute gauge measure is needed.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
