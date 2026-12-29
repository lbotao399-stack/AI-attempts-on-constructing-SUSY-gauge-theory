# Controlling the almost commuting scalar directions

The [extended soft-mass limit](extended_mass.md) has a noncompact flat locus even with the commutator superpotential. We prove the bound needed to determine the power and exclude contributions from singular commuting strata. It works at fixed cutoff for **every compact color group**, without diagonalizing two nearly commuting matrices simultaneously. Constants are allowed to depend on that group.

Use a positive invariant real metric on the Lie algebra $\mathfrak g$ of $G$, with $d=\dim\mathfrak g>0$. Let $T$ be a maximal torus of $G^0$, $\mathfrak t$ its Lie algebra, $r=\dim T$, $k=d-r$, $H=Z_G(T)$ and $\mathcal W=N_G(T)/H$. The quotient is finite and acts faithfully on $\mathfrak t$. Put $\mathfrak m=\mathfrak t^\perp$. Let $p=2$ or $6$ be the number of real scalar columns. At a site write $v=(v_1,\ldots,v_p)$ and
$$
     J(v)=([v_i,v_j])_{i<j},\qquad
     B(c)=\prod_{\alpha\ \rm root}(1+\rho_\alpha(c)),\qquad
     \rho_\alpha(c)^2=\sum_i\alpha(c_i)^2                            \tag{1}
$$
for commuting $c$ transported to $\mathfrak t^p$. Each opposite pair is counted twice, once per real direction, and $\operatorname{ad}(c_i)$ has eigenvalues $i\alpha(c_i)$ on the complex root lines. The product is invariant under changes of torus frame. The abelian case has empty product one.

## 1. Two facts about almost commuting tuples

First there is a commuting $c$ with
$$
                       \|v-c\|\le C\|J(v)\|^{1/2}.                  \tag{2}
$$
Here is a proof for fixed compact algebra. Project away the center, which contributes no bracket and can be restored unchanged. By homogeneity use the unit sphere of the semisimple part and induction on the dimension, with abelian case immediate. It suffices by compactness to work near a fixed commuting unit tuple with a nonzero first entry $x_0$, after permuting entries. Its centralizer algebra $\mathfrak h$ has smaller dimension. By the inverse function theorem for $(Y,u)\mapsto\operatorname{Ad}(\exp Y)(x_0+u)$ on $\mathfrak h^\perp\oplus\mathfrak h$, rotate the nearby first entry to $x_0+u$ in $\mathfrak h$. On $\mathfrak h^\perp$ its adjoint map is bounded below uniformly after shrinking the chart. The other entries therefore have components in $\mathfrak h^\perp$ of norm at most $C\|J(v)\|$. The projected tuple in $\mathfrak h$ has brackets bounded by $C'\|J(v)\|$, by boundedness of the entries. Apply induction and restore the rotation. Finitely many neighborhoods cover the commuting part, and away from them $\|J(v)\|$ has a strictly positive minimum. This proves (2). For integration one may take a nearest commuting tuple. The commuting set is closed, and a measurable choice follows for example by taking successive coordinate minima on the compact set of minimizers, which is a semialgebraic selection.

Second there is a **finite** list of rotations of the $p$ columns such that after one of them, with $x=v_1$ in the rotated tuple,
$$
 \begin{aligned}
   B(c)&\le C(1+\|J(v)\|)^C B_x,\qquad
           B_x=\prod_{\alpha\ \rm root}(1+|\alpha(x)|),\\
   \|[v_i,\xi]\|&\le C\big(\|[x,\xi]\|+\|J(v)\|^{1/2}\|\xi\|\big)
                              \quad(\xi\in\mathfrak g).             \tag{3}
 \end{aligned}
$$
In $B_x$ put $x$ in a Cartan by conjugation. To see this, choose a direction $\theta\in S^{p-1}$ with $|\sum_i\theta_i\alpha(c_i)|\ge c_*\rho_\alpha(c)$ for all roots. For each nonzero root tuple the portion failing this is at most $C_p c_*$ for $c_*$ small, by the distribution of one spherical coordinate. Take a union bound then a fixed finite net, losing a factor two in the constant. Complete each direction to a fixed orthogonal matrix and rotate $v,c$ together. Both $\|J\|$ and $\rho_\alpha$ are unchanged. In the root planes of the commuting tuple the adjoint of its first column now controls every other adjoint map, proving the second line of (3) by (2). The singular values of the two first-entry adjoint maps differ by at most $C\|J(v)\|^{1/2}$ in decreasing order, which proves the product comparison. This step uses rotations for estimates only. It does not rotate the spinor integral by a lattice R symmetry.

## 2. Cost on the tree and the chords

Use the scalar energy in real units
$$
   S_s=\tfrac12\sum_{e=(x,y)}\|\operatorname{Ad}(U_e)v_y-v_x\|^2
                +\tfrac t2\sum_x\|v_x\|^2
                +\tfrac{g^2}{2}\sum_x\|J(v_x)\|^2                  \tag{4}
$$
with $g>0$. Use the four-spinor or two-spinor doubled law of [Extended mass](extended_mass.md), including its optional filter. In tree coordinates write $v$ for the root and $v+\delta_x$ for other sites, $\delta_0=0$, with $\ell=3V+1$ chords. Reserve a fixed positive fraction of the energy for tails. As in [Small mass section 3](higgs_limit.md#3-a-bound-that-keeps-the-broken-fermion-powers), the kinetic form controls both the squared offsets and the sum of the squared chord displacements of $v$. With $c$ as in (2) and $D=1+\|J(v)\|$, for fixed $a>0$ we have
$$
 \begin{aligned}
 \int_G e^{-a\|\operatorname{Ad}(U)v-v\|^2}\,dU
    &\le C D^C B(c)^{-1},\\
 \int(1+\|\delta\|)^l e^{-a\|\delta\|^2-a\|J(v+\delta)\|^2}\,d\delta
    &\le C_l D^{C_l} B(c)^{-(p-1)},\\
     |I_{\rm spin}|
    &\le C D^C(1+\|\delta_{\rm all}\|)^C B(c)^{(p+2)V} .             \tag{5}
 \end{aligned}
$$
Here $I_{\rm spin}$ is the undivided coefficient, allowing any fixed number of bounded fermion insertions, and $l$ in the second line is an arbitrary nonnegative integer.

For the first line the orbit map at $c$ has nonzero singular values $\rho_\alpha(c)$ with the indicated multiplicities, forgetting zeros. In a shell of displacement at most $u$ of $v$, the displacement of $c$ is at most $u+2\|c-v\|$. Use the small-chart volume proof of Small mass (6) on this set, translating one point in each chart. The cost is at most a polynomial in $1+u+D$ times $B(c)^{-1}$. Sum the shells. For the second line the differential of $J$ at $c$ on a root plane has the singular values of the map
$$
                 w\mapsto(\alpha(c_i) w_j-\alpha(c_j)w_i)_{i<j}
$$
on each of the two real directions, up to an orthogonal quarter turn. Its singular value is $\rho_\alpha(c)$ repeated $p-1$ times and zero once when $\rho_\alpha>0$. If $\|\delta\|\le u$ and $\|J(v+\delta)\|\le w$, the norm of the linear term at $c$ applied to $v-c+\delta$ is at most $w+C(u+\|v-c\|)^2$. Combining this bound on each singular axis with the offset ball gives the second assertion by shell summation. No inverse bound on a small nonzero $\rho_\alpha$ was used.

For the third line in (5) use as odd coordinates the vertex spinors $L$ and the algebraic partners $\chi$, with the original principal columns $\eta=L-B_{\rm aux}\chi$. Here $B_{\rm aux}$ is either the identity or a real contraction, distinct from the product $B(c)$. This triangular shear has unit determinant. All kinetic entries are bounded at fixed lattice, including at deficient rank. The scalar-dependent matrix in $L$ is linear in the $v_i$. At $c$ only like root planes couple and each entry is at most $C\rho_\alpha$. By (2) the remaining entries are bounded by $C(D+\|\delta_{\rm all}\|)$. Apply a congruence dividing each $L$ root coordinate at each site by $\sqrt{1+\rho_\alpha}$. There are $4(p+2)/2=2(p+2)$ spin coordinates per real color. Thus undoing the Pfaffian congruence costs exactly $B(c)^{(p+2)V}$. Bounded insertion rows remain bounded in this estimate, which can use the augmented Pfaffian or exterior expansion. This proves (5).

The net exponent after integrating the offsets and chords is
$$
        (p+2)V-(3V+1)-(p-1)(V-1)=p-2 .
$$
The resulting absolute root estimate, absorbing all the $D$ powers by part of the remaining exponential, is
$$
            C (1+\sqrt t\,\|v\|)^l e^{-a t\|v\|^2-a\|J(v)\|^2}
                                          B(c)^{p-2}\,dv .          \tag{6}
$$
Allowing the polynomial here covers the scaled scalar insertions. The constants can change from line to line. One still has uniform Gaussian tail control of the offsets, chord displacements and site brackets after reserving their fraction of the energy. For six scalars a fourth power of $B(c)$ is left in (6). Discarding it would change the question.

## 3. The root integral and all walls

Use (3), summing over the fixed finite list of rotations. On the shell $\|J(v)\|\le u$ put $x$ in the fixed Cartan by the Lie algebra Weyl formula for $G^0$. Project every other column to $\mathfrak t$ and the root planes in this frame. The second line of (3), applied to a fixed regular unit $\xi\in\mathfrak t$, gives an off-Cartan bound $C u^{1/2}$, since $[x,\xi]=0$ and $\operatorname{ad}\xi$ is bounded below on $\mathfrak m$. The direct bracket with $x$ controls every root entry by $u/|\alpha(x)|$ for nonzero denominator. Hence the available length per real root direction of each remaining column is at most
$$
                         C(1+u)/(1+|\alpha(x)|).
$$
If there are no roots just use the whole Cartan. The product volume is at most $C(1+u)^C B_x^{-(p-1)}$. The Weyl density of $x$ is at most $C B_x$. With (3) the powers cancel **exactly** against (6).

Consequently after integration over non-Cartan variables and summing Gaussian shells, the scaled mass $t^{pr/2}$ times (6) is dominated on the $p$ remaining scaled Cartan entries by
$$
                 C(1+\|q\|)^l e^{-a'\|q\|^2}\,dq,\qquad
                           q\in\mathfrak t^p .                       \tag{7}
$$
The off-Cartan entries on each bounded shell tend to zero after scaling by $\sqrt t$. In using the estimate one has enlarged the sets in the root variables, retaining the chosen bounds, so it also holds with any further restriction in the displayed Cartan entries. Large shells are uniformly small.

In particular we have tightness and the bound $O(t^{-pr/2})$ for all the absolute integrals in question. Moreover we may exhaust the leading contribution by compact subsets of commuting tuples with stabilizer exactly $H$, up to conjugation. Indeed in each of the finitely many rotated charts discard a neighborhood of $q=0$, large $q$, the root hyperplanes in the first scaled column and the fixed subspaces there of nonidentity elements of $\mathcal W$. Their costs can be made arbitrarily small by (7). A tuple with that first column has centralizer Lie algebra $\mathfrak t$. Its group stabilizer normalizes $T$ and its class in $\mathcal W$ fixes the first column, hence is trivial. Restore the column rotation and all color frames. Their images of the compact good sets still give compact subsets of this regular locus. The original scaled tuples on bounded shells approach them. This argument includes extra finite stabilizers of disconnected groups and every intersection of root walls. It does not weight the regular set by a Vandermonde singularity.

The remaining local calculation, including the orientation of the saturated spinors, is in [Extended mass](extended_mass.md). [Checks](check_extended_mass.py) test the real normal singular values and all powers of the determinant.
