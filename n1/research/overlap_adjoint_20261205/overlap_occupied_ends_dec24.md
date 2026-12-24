# An inverse and two open fermion ends uniform in the block width

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C17 and C18. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [bands (1)–(6)](overlap_occupied_bands_dec24.md)
through **af73324ff37411a9928bb8743d4f836ebbe62f2e**.
Here both the incoming and outgoing reference links are
flat, first the identity and then arbitrary consistent
flat holonomies. Constants below are independent of $M,L$,
the period and the spin structure. We need a replacement
for the differentiable column after (119.17) in
[November §119](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02)
for a box with just **one** average.

## 1. The augmented inverse

Use orthonormal cell Fourier coordinates with coarse momentum
$p$ and fine aliases $q_l=(p+2\pi l)/L$ for centered $l$.
The column $S^\dagger$ in [rectangular (1)](overlap_occupied_determinant_dec24.md)
has entries
$$
 t_l=(\theta_{LM}/\theta_M)^{1/2}e^{-\mathrm i q_l\cdot r_0}
                                    h_L(q_l)^j ,
$$
where the free cell is centered at $r_0$. In the measured
box $r_0$ has all components $(L-1)/2$. The smooth column
uses centered offsets and $r_0=0$ in those coordinates.
The phase follows by summing the column entries against
$e^{-\mathrm i q_l\cdot r}$ on the fine offsets $r$.
The normalized alias transform contributes $L^{-2}$.
In particular the constant entries of the unscaled real
box are $L^{-2}$ in position coordinates.

Take $P=\bigoplus_l P_M(q_l)$, $H=P_{LM}(p)$ and no
displacement. Away from zero write $X_l=X_M(q_l)$,
$X'=X_{LM}(p)$ for the graph matrices. Since
$h_{LM}(q)=h_L(Mq)h_M(q)$, grouping fine aliases gives
$$
   X'=S X S^\dagger
     =\sum_{\substack{l\\\mathrm{aliases}}}|t_l|^2 X_l,
     \qquad X=\bigoplus_l X_l .                                    \tag{1}
$$
This computation uses the ratio of the two $\theta$ values,
including its finite-$M$ correction in the box case.
The Fourier bounds in bands §2 give
$$
 \begin{aligned}
 |t_0|&\ge c L^{-1/2},\qquad
 |t_l|\le C L^{-1/2}\prod_{\substack{\mu\\\mathrm{axes}}}
                                  (1+|l_\mu|)^{-j},\\
 \|S\|&\le C L^{-1/2},\qquad
 \|X_l\|\le C L/|l|\quad(l\ne0),\qquad \|X_0\|\le C L/|p| .
 \end{aligned}                                                       \tag{2}
$$

For $A$ of rectangular (3) solve
$A(u,w)=(f,g)\in F_+\oplus G_-$.
The occupied and empty conditions give
$$
 \begin{aligned}
 u_+&=f-S^\dagger w_+,\qquad u_-=Xu_+,\\
 w_+&=-X'^\dagger w_-,\qquad
 w_-=(1+X'X'^\dagger)^{-1}(g-SX f).
 \end{aligned}                                                       \tag{3}
$$
Since $X'X'^\dagger=|v_{LM}|^2 1$, the stacked column
in (3) applied to $g-SXf$ has norm
$(1+|v_{LM}|^2)^{-1/2}\le C|p|$ by (5) of bands and its
pole estimate. Consequently $\|w\|\le C(\|g\|+\sqrt L\|f\|)$,
$\|u_+\|\le C(\|f\|+\|g\|)$, and all nonprincipal
$u_-$ together cost at most $CL(\|f\|+\|g\|)$.
Solve for the last entry by
$$
    \overline t_0\,u_{-,0}
       =g-w_--\sum_{\substack{l\ne0\\\mathrm{aliases}}}
                                      \overline t_l\,u_{-,l}.
$$
Cauchy–Schwarz and (2) bound this entry by
$CL(\|f\|+\|g\|)$ as well. The ranks on the two sides
agree also at zero by (4) of bands. Continuity of
$AA^\dagger$ in the fixed target space therefore yields
$$
            \boxed{\|A^{-1}\|\le C L }                              \tag{4}
$$
on the entire real momentum torus. No inversion of the
zero-momentum physical operator was used.

## 2. Open columns

Let $E$ denote either $E_h$ or $E_p$ of rectangular (6).
For $z\in\operatorname{ran}H$, the hole end solves
$A(u,w)=A_G z$ with $w=0$ and
$$
                 (E_h z)_l=t_l\binom{z_+}{X_l z_+}.                 \tag{5}
$$
Indeed (1) gives $S u_-=z_-$. Thus $Y=0$ in rectangular
(5), with the complete scalar $\lambda$ kept. For
$z\in\ker H$ the particle end has the entries
$t_l(-X_l^\dagger z_-,z_-)^T$. To see this, write
$(f,g)=(A^\dagger)^{-1}(0,z)$. Then $(f,S^\dagger g)$
is in $\ker P$, and $(Sf,g)$ has $\ker H$ projection
$z$. Taking $g=z_-$ and $f_l=-X_l^\dagger t_l z_-$
satisfies both conditions. This proves the formula by
(4). Extend both ends by zero on the unused coarse subspace.

The full columns including the coarse projections have
analytic continuations to a **fixed** strip in $p$.
A conjugated analytic expression on the real cube denotes
its entrywise reflected continuation, with transpose for
an adjoint. For $l\ne0$ use the bounds of bands §2
on that strip at $q_l$, obtaining (2) there for those
aliases. The same geometric-sum proof gives both bounds
on $t_l$, including the lower bound on $t_0$ at a smaller
strip. To avoid a complex pole at $l=0$ use the exact
identity
$$
 |t_0|^2 X_0 P_+H=P_- H-
        \sum_{\substack{l\ne0\\\mathrm{aliases}}}
                               |t_l|^2 X_l P_+H .                    \tag{6}
$$
Here $|t_l|^2$ continues by dropping the phase and using
$h_L^{2j}$. The sum has norm bounded independently of $M,L$
by (2). This gives $\|X_0 P_+ H\|\le CL$. The same argument
on the complementary graph gives
$\|X_0^\dagger P_-(1-H)\|\le CL$ with the reflected
continuation. Thus for either end in alias coordinates,
$$
        \|E_l(p)\|\le
       \frac{C\sqrt L}{1+|l|}\prod_{\substack{\mu\\\mathrm{axes}}}
                                      (1+|l_\mu|)^{-j}.             \tag{7}
$$
At a cube boundary reindex the aliases modulo $L$.
The $L$ odd geometric sums, integer offsets and occupied
projections are periodic, so after inverse cell transformation
these are analytic periodic columns.

## 3. Pointwise and square bounds with spatial decay

Let $r$ vary over the $L^4$ cell offsets, and write
$E(r,y)$ for the position kernel from coarse site $y$
to offset $r$ in the zero cell, with spin and color still
present. Let $\nabla_\mu$ here be the first **ordinary free
forward difference** in the fine endpoint in direction
$\mu$, with the coarse cell shift at its boundary.
For some $c>0$,
$$
 \boxed{\begin{aligned}
 \sup_r\sum_{\substack{y\\\mathrm{coarse\ sites}}}
               e^{c|y|}\|E(r,y)\|&\le C L^{-3/2},\\
 \sum_{\substack{y\\\mathrm{coarse\ sites}}} e^{c|y|}
  \left(\sum_{\substack{r\\\mathrm{cell\ offsets}}}
                    \|E(r,y)\|^2\right)^{1/2}&\le C\sqrt L,\\
 \sum_{\substack{y\\\mathrm{coarse\ sites}}} e^{c|y|}
  \left(\sum_{\substack{r\\\mathrm{cell\ offsets}}}
                    \|\nabla_\mu E(r,y)\|^2\right)^{1/2}
      &\le C L^{-1/2}.
 \end{aligned}}                                                     \tag{8}
$$
The same estimates hold with any fixed polynomial in
$|y|$ at a smaller exponential rate. On a finite torus
use periodic distance and sum the images with their
actual winding signs.

Indeed the position column at fixed $p$ is
$L^{-2}\sum_{l\ {\rm aliases}}e^{\mathrm i q_l\cdot r}E_l(p)$.
The phase is uniformly bounded in the strip. Even for
$j=1$, the sum of the majorant in (7) divided by $\sqrt L$
is bounded. On $2^m\le|l|_\infty<2^{m+1}$ its sum is at
most $C2^{-m}(1+m)^4$ by the four harmonic sums.
This proves the first bound before contour displacement.
For the others the alias transform is unitary at real $p$.
At complex $p$ it differs by an offset diagonal multiplier
of bounded norm. Use the square sum in (7), and for the
difference insert $e^{\mathrm i q_{l,\mu}}-1$ with modulus
at most $C(1+|l|)/L$. The resulting squared bounds are
$CL$ and $C/L$ because the four squared harmonic factors
are summable. Taking the contour shift separately in each
direction according to the sign of $y$ gives (8).
For the fourth-power column this proof also gives the
pointwise first and second difference bounds
$CL^{-3/2-d}$, $d=1,2$, by absolute summation.
We will use the last line of (8) for the single box.

Commuting flat holonomies can be put on seams, simultaneously
diagonalized on complex color and implemented by periodization
on the cover. For a consistent coarse flat field the total
holonomies and the spin signs are the same on the two
lattices. All paths of a given displacement have that same
transport on the cover in a flat frame. This proves (4)
and (8) there, with ordinary differences in the lifted flat
frame or parallel differences in the original one.
The estimates concern reference ends, not an assertion of
flatness under the gauge integral.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
