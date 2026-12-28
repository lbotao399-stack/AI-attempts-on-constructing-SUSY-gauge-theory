# Zero bare masses at the prescribed Yukawa coupling by a boundary phase

There is an alternative to lifting the flat directions with a bulk operator. Keep **every coefficient** of [the undamped SQCD regulator](regulator.md) at $t=0$, $\mathcal W=0$, including $y_+=g/\sqrt2$. In one direction of period $L$ replace only the scalar kinetic difference on the seam by
$$
                       e^{i\theta} W(U_e)\phi_y-\phi_x .                      \tag{1}
$$
Use the same phase on all complex scalar components, including both fundamental and dual in SQCD. Keep the original four spin cuts, gauge links, Yukawa terms, overlap and auxiliary pairs. This is a scalar boundary condition. It preserves gauge invariance and the [global R change of variables](regulator.md#A-finite-axial-identity-including-the-Yukawa-interaction) but changes the supersymmetry variation at the seam. We do not assume the common phase is a nonanomalous flavor symmetry of the interacting theory.

## 1. Precise claim

Call a phase **resonant** when
$$
       \exists\,z\in E,\quad \|z\|=1,\quad \mu(z)=0,\quad
              \exists\, h\in G,\quad e^{i\theta}W(h)z=z .                     \tag{2}
$$
The set of such phases is finite for a fixed finite-dimensional module. Write $K_\theta$ for the changed kinetic action and $M=g^2\sum_x|\mu(\phi_x)|^2/2$. We use $W\ne0$ and the assumptions of [the all-flavor theorem](higgs_limit.md).

**Theorem.**
* Off (2), all fixed polynomial source coefficients are absolutely integrable at zero bare masses. At (2) even the absolute vacuum integral diverges for $y_+\ne0$.
* Let $Z(t,\theta)$ include an optional $t\ge0$. Throughout a punctured neighborhood of $(0,0)$ on this half-plane the denominator is **nonzero at the given coupling**. More precisely with $u=t+\theta^2/L^2$,
$$
        u^m Z(t,\theta)\longrightarrow C,\qquad
        u^m Z_{\rm abs}(t,\theta)\longrightarrow C>0 .                       \tag{3}
$$
Here $m,C$ are exactly those in [the mass theorem (1)–(2)](higgs_limit.md). The same results for link, fermion, meson, baryon and arbitrary polynomial sources apply with $\sqrt u\,\phi$ in place of $\sqrt t\,\phi$.
* On the open arc from zero to the first positive resonance, the zero-bare-mass denominator can vanish only at a discrete set of phases. On any countable sequence of lattices with this fixed matter representation, gauge coupling allowed to vary over positive values, **one fixed phase** in any open subinterval outside a countable exceptional set works simultaneously for the entire hierarchy. There is no assertion of a uniform lower bound after division.

For $SU(N)$ with $f$ defining pairs the full list is especially simple:
$$
 \begin{array}{ll}
 f<N: & e^{2i\theta}=1 ,\\
 f\ge N: & e^{2i\theta}=1\ \text{or}\ e^{iN\theta}=1 .
 \end{array}                                                               \tag{4}
$$
For $U(N)$ only the first condition occurs. Indeed a nonzero D-flat point with $QQ^\dagger=\widetilde Q^\dagger\widetilde Q$ has nonzero meson, since the two ranges agree. If their difference is $cI$, $c\ne0$, one side has full rank and some baryon minor is nonzero. Invariants of degrees $2,N$ must be unchanged by the putative phase. Conversely use a single real pair and a special unitary rotation flipping its occupied color and one other color, or use a full-rank $Q$ with $QQ^\dagger=I,\ \widetilde Q=0$ and a center element. For $U(N)$ use $-I$ for the flip. A phase acting oppositely on $Q,\widetilde Q$ leaves the meson unchanged and does not give this argument.

## 2. Finiteness and an explicit coercivity estimate

First, if $K_\theta=M=0$, all scalar norms agree by connectedness. At a nonzero norm, transport around the chosen cycle through any root gives (2). Conversely at (2) take all site fields equal to $z$ and links one except $h$ on the seam. Every plaquette is then one. Thus off (2) the minimum of $K_\theta+M$ on the full scalar unit sphere times the compact link domain is positive. At radius at least one the action dominates this minimum times the squared radius. This proves absolute integrability and permits all integrations by parts. The argument also gives a locally uniform Gaussian estimate for small complex changes of $\theta$ by continuing the two phases $e^{\pm i\theta}$ separately in the expanded kinetic polynomial. This proves real analyticity on each nonresonant arc.

Here is a more quantitative bound near zero, including disconnected groups. Take $D=|\pi_0 G|$, so $h^D\in G^0$. Conjugate $h^D$ into a fixed maximal torus of the identity component, using the same rotation on $z$. In integral weight coordinates let $\nu_j$ run over the distinct weights of $E$, and $p_j$ be the squared lengths of the projections of a unit $z$. Then $\sum_j p_j\nu_j$ is the torus moment up to fixed coordinates and sign. For every subset of weights whose convex hull contains zero choose one rational convex combination with value zero, and clear denominators to get a nonnegative integer relation of sum $b$. This is possible by solving a finite rational linear system at a vertex. Take $B$ the maximum of these finitely many $b$.

There are $\eta,\epsilon>0$ so that when $|\mu(z)|\le\eta$, the weights with $p_j\ge\epsilon$ have zero in their convex hull. Indeed otherwise discard the small weights and renormalize. The new convex combination has norm at most $(C\eta+\epsilon\sum_j|\nu_j|)/(1-\epsilon\,\#\{j\})$, smaller than the least positive distance of zero from any of the finitely many hulls missing it. If all weights are zero take any sufficiently small $\epsilon$.

Write $d_\theta=\|(e^{i\theta}W(h)-1)z\|$. The corresponding discrepancy for the $D$th power is at most $D d_\theta$. On each retained weight its scalar phase discrepancy is therefore at most $D d_\theta/\sqrt\epsilon$. Multiplying along the chosen relation cancels the torus phases and gives
$$
       |e^{iDb\theta}-1|\le bD d_\theta/\sqrt\epsilon .
$$
At (2) this proves finiteness, and for $|\theta|\le\pi/(DB)$ and $|\mu(z)|\le\eta$ it gives $d_\theta\ge 2\sqrt\epsilon\,|\theta|/\pi$.

Apply the bound at each nonzero site to $z=\phi_x/\|\phi_x\|$ and the cycle starting there. The squared discrepancy times $\|\phi_x\|^2$ is bounded by $L$ times the sum of kinetic differences squared along that cycle, by unitarity and telescoping. Sum over starting sites and divide by $L^2$, since each bond on that axis occurs $L$ times. At the other sites the D potential is at least $g^2\eta^2\|\phi_x\|^4/2$. Completing the square gives, with $a=4\epsilon/\pi^2$,
$$
 K_\theta+M\ \ge\
       a\,\frac{\theta^2}{L^2}\,R^2
         -\frac{a^2 V}{2g^2\eta^2}\frac{\theta^4}{L^4} .                     \tag{5}
$$
The weight constants depend on the group and representation, not the lattice size. For example the additive price at fixed shape in four dimensions is $O(\theta^4/g^2)$. This lower bound is for the boson action. It does not control the integrated sign by itself.


## 3. The small-phase asymptotic with no change to a bulk parameter

Use a spanning tree avoiding the seam. Such a tree exists since deleting all the seam bonds leaves the box connected. Write $\chi_e=1$ on the positive seam, zero elsewhere. The [estimates (6)–(7)](higgs_limit.md#3-a-bound-that-keeps-the-broken-fermion-powers) apply with $U_ev-v$ replaced by $e^{i\theta\chi_e}U_ev-v$. In a chart meeting the displacement ball, comparing two group elements cancels the common phase. The resulting small exponential estimate is unchanged. The tree, moment, source and Pfaffian estimates are unchanged as well. Reserve part of the positive action for (5) and part for all the previous bounds. Thus (7) there holds with $e^{-c u\|v\|^2}$ and a fixed changed constant for small $\theta$. With $s=u^{-1/2}$ the very same root lemma controls all rank strata and tails.

On a regular patch use (8) there. Bounded twisted chord displacement still localizes $U_e$ to an $O(1/s)$ tube of $H$ since $|\theta|s\le L$. Pass to any subsequence on which $\theta s\to b$ and $t s^2\to a_0$, so $a_0+b^2/L^2=1$. At the order used in (9) there, the seam adds $i b\chi_e z$ to the kinetic difference. Here $z\in N_z$ since $z^\dagger Xz=0$ by D-flatness. Both the gauged orbit part and the Gaussian shifts in the moment integration are therefore unchanged. Only the singlet term in (9) there is replaced by
$$
             \sum_e\|u_y-u_x+i b\chi_e z\|^2 .
$$
On the periodic lattice $\chi_e$ differs from the constant one-form $1/L$ on the chosen direction, zero transversely, by an exact difference. In coordinates $0,\ldots,L-1$ that difference is the forward difference of $-x_\parallel/L$. Choose its additive constant to vanish at the root. Translate the freely integrated $u_x$ by this function times $i b z$. The constant form is orthogonal to every gradient by telescoping. The resulting factor is $\exp[-V b^2\|z\|^2/L^2]$ times the original singlet determinant. This variable change is made **after** the moment Gaussians in $b_x$ are integrated. The Pfaffian and every limiting source in [the prescription (11)](higgs_limit.md#6-conclusion-and-all-source-words) were already independent of the offsets. Together with the mass factor $e^{-Va_0\|z\|^2}$ this gives exactly $e^{-V\|z\|^2}$ for every subsequential pair. The estimates above allow patch and tail removal. This proves (3) for all approaches and gives the asserted zero-free neighborhood. Analyticity and nonidentity on the adjacent arc prove the discrete and countable exceptions statements.

For a fixed phase as the number of sites grows the approximation (3) does **not** follow just from $\theta^2/L^2\to0$. No uniform-in-box error in this asymptotic is being used.

## 4. Divergence at every resonant phase

Fix $(z,h)$ in (2), write $k_0=\dim \mathfrak g z$, and use $H,T_z,N_z,\mathfrak m$ of the [slice proof](higgs_limit.md#2-the-moment-estimate-including-singular-strata) at this point, which need not be principal. In the tree frame restrict the root to
$$
      W(g_0)(s z+u_0+i b_0/s),\quad
             u_0\in N_z,\quad b_0\in T_z
$$
with $g_0$ in a small section of $G/H$ and small fixed balls for the offsets. This is a normal chart to the orbit of $s z$ with volume comparable to one. The $s^{k_0}$ orbit Jacobian cancels $s^{-k_0}$ in the imaginary tangent. Apply the same common frame to the other sites and links. At other sites use $s z+a_x+u_x+i b_x/s$ as in (8) of the limit proof. On each chord use $\exp(X_e/s) h^{\chi_e} h_e$ with $X_e$ small in $\mathfrak m$ and $h_e$ near one in $H$. These charts have volume comparable to $s^{-k_0}$ for each nonroot site and chord, since $h$ normalizes $H$. In total the volume is bounded below by a constant times $s^{-4k_0 V}$. The kinetic and D terms are bounded by the zero leading differences and the vanishing first moment derivative on $T_z+N_z$. The plaquette density is positive uniformly on a sufficiently small patch.

It suffices to show the limiting Pfaffian after dividing the broken summed gluinos by $s$ is nonzero at the patch center. As before the $4k_0V$ forced pairs have nonzero determinant. The residual holonomy is one except on the chosen seam where it is $h$. All color blocks of $D,1-D$ are invertible there. Indeed diagonalize the unitary holonomy and use plane waves with that one momentum shifted. At least one **other** axis has its original even antiperiodic cut, excluding every mode with all sines zero. The adjoint action of $h$ preserves $\mathfrak h,\mathfrak m$, so the remaining gluino factors are nonzero.

For the matter, $W(h)$ preserves the complex tangent $T_z+iT_z$ since $W(h)Xz=e^{-i\theta}(\mathrm{Ad}(h)X)z$, hence also $N_z$ and by reality its conjugate. Eliminate the original matter at this test point using the invertible $D-1$ as in section 5 there. The remaining $D/(1-D)$ exchanges chiralities and is invertible on $N_z$ in color, as well as on its conjugate. Its positive input into $N_z$ pairs nondegenerately with the negative column in $\overline{N_z}$, because the transpose of the conjugate orthonormal frame is the Hermitian adjoint. The other chirality gives the skew transpose. Thus the remaining normal form after saturation is nonsingular. This argument works at any rank $k_0$, including zero. By continuity the full Pfaffian has absolute value bounded below by $c s^{4k_0V}$ on a smaller fixed patch for large $s$. The power cancels the volume price. Taking disjoint root norm intervals proves divergence. This last assertion is absolute and makes no claim about cancellation of nonzero resonant-angle contributions.

## 5. Ward and physical scope

For the finite BV variation keep [the same table on the box](matter_bv.md#4-pullback-to-the-interacting-lattice). The independent scalar force of a seam link has the explicit extra contribution
$$
 Q(K_\theta-K_0)_e=
 -(e^{i\theta}-1)Q(\bar\phi_x^T W(U_e)\phi_y)
 -(e^{-i\theta}-1)Q(\bar\phi_y^T W(U_e)^{-1}\phi_x).
$$
All three factors in each word move. Use $P_\nu$ from that table on the same changed action as well. This keeps the square of the chosen table unaltered, with a different scalar row of the weighted equation. Taking the phase as a scalar kinetic term in the fundamental box avoids presuming a global SUSY parameter compatible with that twist. Positioning this seam far from test insertions does not by itself prove decay of the induced breaking in a massless theory. In particular (3) rules out interpreting removal of the boundary phase first in a fixed box as a finite-moment massless vacuum.
