# Supercurrent flux on the local fields

This is a direct argument on the changing schedule for compact simply connected simple $G$. In addition to the action on the quotient by constants, we keep the term detected by a change of spin structure. The normalizing factor of the free flux depends on the metric used on the gluon. We compute it before taking the charge-normalized current.

## 1. Hypotheses and claims

Use all hypotheses of [Local generation](simple_generation.md), [Conservation](simple_breaking.md), [Periodic comparison](simple_periodic.md) and their inputs. In particular use the actual physical renormalized labels, the equations and short-distance estimates and the corrected scalars for translations. In this note [Action](../overlap_supercharge_action_dec25.md), [Algebra](../overlap_supercharge_algebra_dec25.md), [Free flux](../overlap_physical_charges_dec25.md), [Symmetry](../overlap_schedule_symmetry_dec26.md) and [Zero](../overlap_vacuum_energy_zero_dec26.md) refer to the versions at [Start](simple_start.md). We use the indicated proofs in those notes. We need no comparison to an earlier set of limiting fields. All the interacting assertions here are conditional on the analytic estimates.

Take either the four-space limit in [Positive products](simple_positive.md), or the first limit at a fixed physical period $3^i$ with $D_{A,i}>0$, with further subsequences for the currents and coordinate changes. In the latter case use small coordinate balls and specify the spin trivialization. A word has fields with mutually separated smooth compact supports. Write
$$
 \begin{split}
    \mathcal Q_w&=\mathcal V_w/\mathcal N_w,\qquad
    [O](v;g)=O(v;g)-\omega_A(O(v;g)),\\
    \mathsf q_\alpha E&=J_{\mu\alpha}(\partial_\mu f) E,\qquad
    \bar{\mathsf q}_{\dot\alpha} E
                  =\bar J_{\mu\dot\alpha}(\partial_\mu f) E .
 \end{split}                                                         \tag{1}
$$
Here $\omega_A$ denotes the normalized physical functional, including in four-space. The full list $\mathcal V_w$ includes derivatives of the profile, with their weight, in a given parity. A null label has its centered field zero beside every separated word. The cutoff $f$ is one near the supports in $E$ and zero near other fields, with compact support in the chart. Use the current pair of Conservation, with the phases related by reflection as in Free flux section 2. The additive cyclic charge is modulo $m=2h^\vee$, and $\mathsf q,\bar{\mathsf q}$ have charges $-1,+1$. Set $t^\nu_{\alpha\dot\alpha}=(\gamma_\nu C^{-1})_{\alpha\dot\alpha}$, with $\alpha$ a plus and $\dot\alpha$ a minus index.

The following hold.

1. Each spin component gives a unique linear map $Q:\mathcal Q_w\to\mathcal Q_{w+1/2}$ and a scalar linear form $c$ with
$$
        \mathsf q[O](v;g)=[O](Qv;g)+c(v)\int g                         \tag{2}
$$
beside all separated words, and likewise for the barred component. The maps agree on the smaller lists and commute with translations and derivatives. A derivative has zero scalar. The action on words is by the graded product rule, with the scalar term included.
2. The same-chirality anticommutators of fluxes vanish. There is a number $a>0$ and a mean-zero symmetric conserved tensor $\Theta$ of weight four with
$$
       \{\mathsf q_\alpha,\bar{\mathsf q}_{\dot\alpha}\}
          =a\sum_\nu t^\nu_{\alpha\dot\alpha}\mathsf p_\nu,\qquad
       \mathsf p_\nu E=\Theta_{\mu\nu}(\partial_\mu f)E .               \tag{3}
$$
This is an identity of nested fluxes on all words. The classes of the six bilinears have $\mathsf p_\nu=\partial_\nu$ with the convention $(\partial_\nu B)(g)=-B(\partial_\nu g)$. Section 4 specifies the current multiplet. Identifying $\mathsf p_\nu$ with translation on fields outside that multiplet needs a further argument.
3. The coefficient of the unit in $\bar{\mathsf q}_{\dot\alpha}J_{\mu\alpha}$ is $\mathfrak m\,t^\mu_{\alpha\dot\alpha}$ per unit integral of the test. The reverse flux has the same $\mathfrak m$. In a fixed box, with $\mathcal V_i^{\rm phys}=3^{4i}$, put
$$
       e_i=-\mathfrak m/a,\qquad
       \mathfrak D_i=w_P-r_i\omega_A,\qquad r_i=D_{P,i}/D_{A,i}.
$$
Use the **same** bare representatives for the labels in the two terms of $\mathfrak D_i$. For the neutral even classes of weight four evaluated on profile one, this difference kills the null directions and total derivatives, and
$$
        \mathfrak D_i\big(\Theta_{\mu\nu}(1)\big)
                  =r_i e_i\mathcal V_i^{\rm phys}\delta_{\mu\nu}.      \tag{4}
$$
It is independent of the choices of scalar representatives. Here $w_P$ is normalized by the antiperiodic vacuum. No division by $D_{P,i}$ occurs. Rescaling $J$ and its reflection multiplies $\mathfrak m,a$ by the same positive factor.

## 2. Localization of the action

At a fixed period all estimates for the compactness, conservation and null-space tests used here follow before the large-period limit. For clarity, the product estimates at zero use the bound on the terminal exterior density and $D_{A,i}>0$. In [Short distances](simple_short_distance.md) section 2 the error due to the bottom arrays is then at most $C_i P_q^C M_{0,q}^{-29/10}$ directly, including beside a fixed separated word by the mixed cover. No reflected tiling is needed. The Gaussian window is unchanged. The proofs of [Equations](simple_equations.md) use that short window, one-column remainders and these same separated estimates. The fixed-period step of Conservation gives its conserved current, with uniqueness proved by (8) there using a bump much smaller than the period. For $P$ the bare change of variables on the support of a chart is identical with its spin signs removed. Every local equation is projected on the same charge in the two systems. Its error still tends to zero. For the errors in Conservation section 5 this follows by using (5)–(6) of Periodic comparison with the bounds in Conservation sections 2–4. More explicitly, the transported remainder to level $s$ is bounded by $C_\eta M_{0,N}^{1+\eta}M_{s,N}^{-2+\eta}$ times at most a fixed power of $x_s M_{0,s}$, after the first bounded segment, and occurrences meeting a distant spectator have the mixed cover gain. This tends to zero at each fixed $s$ and is bounded by a fixed power at its own level. On a partial join distinguish the remainder and pay the polynomial sublist bounds of Columns. Derivatives of the separated spectator use the same fine-stencil estimate. This proves conservation also for $w_P$ against separated words on the periodic torus. A partition of unity deals with any number of charts.

Consequently (1) is independent of the cutoff, and cutting the support into components gives the graded product rule, by moving the odd shell through the preceding factors. We give details of (2), using the thin-shell argument of Symmetry sections 3–5, because using only the first two weights in the list would leave a gap for higher-rank groups. Write $M=M_{0,q}$ and $\eta=1/100$. Take $g$ supported in a ball, $W$ disjoint from it, and consider the covariance of the left side of (2) with $W$. Insert the continuous partition
$$
       a_q^{-4}\int\chi((x-z)/a_q)\,dz=1,\qquad \int\chi=\int\psi=1
$$
and use $f_z=\phi((x-z)/a_q)$, with $\phi=1$ near both $\chi,\psi$. The notation for a rescaled profile is $\chi_z$. Taylor-expand $g(z+a_q y)$ at $z$ through a fixed large degree. Each term on the inner profile has shape $y^\gamma\chi(y)/\gamma!$, multiplied by $a_q^{|\gamma|}\partial^\gamma g(z)$. The finite seminorm bounds of Positive products make the discarded remainder $O(M^{-1})$ after the integral by taking enough derivatives. Their order is fixed by the original list, independently of the Taylor degree.

In the thin coordinates of Local generation, the shell costs at most $C M^{1/2+\eta}$ including its derivative, and the inner label $C M^{w-4+\eta}$. These are the upper transport estimates of Columns with profile derivatives counted in the weight. For each fixed shape subtract a thin $O(d_2,\psi)_z$ from the normalized inner label to kill its one-root readings through $w-1$. For the shell there are no readings below $7/2$. Apply Local generation (4)–(6) to the resulting pair, subtracting also $O(d_{12},\psi)_z$ through $w+1/2$. Here
$$
       |d_2|+|d_{12}|\le P_q^C,\quad
       \theta_1=7/2-\eta,\quad\theta_2=w-\eta,\quad
       \theta_{12}=w+3/2-3\eta .
$$
Use these in the last step of Local generation section 2 and center the labels. The cost of centering an input against the other is bounded by the product of their two errors with exponents $\theta_1,\theta_2$ up to the indicated $O(\eta)$ losses, as in Symmetry (10). The scalar of the pair drops out in the covariance. Choose the coefficients at one grid point first and take a convergent subsequence for all fixed shapes and $q$. Translation of the limiting centered expressions allows the same coefficients for all centers against translated spectators on the same compact class. Thus the total error, with all factors restored, is at most
$$
           C\, M^4 M^{1/2+\eta}M^{w-4+\eta}
                         M^{-w-3/2+5\eta}=O(M^{-9/10}).
$$

The single thin field left by the pair subtraction has the fixed-coordinate bound $C P_q^C M^{4-u-|\beta|+\eta}$ on derivatives of order $|\beta|$ at field weight $u$, including the profile Taylor derivatives. Indeed each lowering $v\to u$ inserts at most $v-u$ derivatives with factors $\rho_s=b_s^2 a_s$ per derivative. The bound follows from $\rho_s\le P_q^C a_s$ and $a_s\ge a_q$ in the product of step matrices as in Symmetry (11). The integral over $z$ is a convolution, whose Taylor derivatives have just the same bound. Thus after the two outer factors all terms above total weight $w+1/2$ cost $O(M^{-1+4\eta})$ or smaller. For the $d_2$ term put back the original fixed shell around its support, then apply induction on $w$ in the same parity. The initial $d_2$ is zero at the lowest weight. The restored inner factor costs only $M^{w-4+\eta}$. Terms with $u+|\beta|>w$ again cost $O(M^{-1+4\eta})$ after the fixed lower action. This gives a sequence of classes through $w+1/2$ independent of $g,W$ up to vanishing errors. Their values against finitely many test pairs separating this finite-dimensional quotient converge to the given covariances. Therefore the classes converge and give the unique map in (2) on the entire test class. The finite sublist of Taylor derivatives contributing to the classes is independent of the order used to control the discarded remainder.

The omitted scalar is a translation-invariant distribution in $g$ and so is a constant times its integral in a chart. For a null class, the centered label can be tested beside the shell itself, giving zero. Covariance under proper signed permutations and the cyclic symmetry is inherited, and derivatives follow by taking derivatives on the profile. The same proof works for any centered conserved current of weight $u$ and parity with lowest nonconstant weight $u_0$ if $s=u-3$ is nonnegative and $s+1\le u_0$, replacing $1/2$ by $s$ throughout. The output weight is $w+s$. We only need $u=4$ in this additional case.

## 3. Fixing the normalization

In this section use the metric of Short distances **on both** the color of the curvature and the orthonormal slot labels. Thus $S_\mu=\gamma(F)\cdot\gamma_\mu X$ denotes that reading, with the appropriate output chirality. Absorb any fixed change from [Current (1)](simple_current.md) in the coefficient of $S_\mu$. In field order the two free kernels of Free flux (1) have
$$
        \kappa=1/\pi^2,\qquad \kappa'=1/(4\pi^2).
$$
In fact the inverse Laplacian is $1/(4\pi^2|x|^2)$, the raw spinor covariance has the numerator $-2i\gamma\cdot p\, C^{-1}$ and the two factors $i$ of field order give the minus sign in the spinor kernel $-\kappa\slashed x C^{-1}/|x|^4$. This is also the sign giving the positive matrix in the reflected form in Free flux (2). The spin calculation of its Lemma 1 is color by color. With $\gamma(F)=\tfrac12 F_{\mu\nu}\gamma_\mu\gamma_\nu$ it gives
$$
 \begin{aligned}
  q^S_\alpha X_\beta&=2(\gamma(F)C^{-1})_{\alpha\beta},&
       q^S_\alpha X_{\dot\beta}&=0,\\
  q^S_\alpha F_{\mu\nu}&=-
       \big(\partial_\mu(\gamma_\nu X)_\alpha-
                         \partial_\nu(\gamma_\mu X)_\alpha\big),&
  \{q^S_\alpha,\bar q^S_{\dot\alpha}\}&=
                 4 t^\nu_{\alpha\dot\alpha}\partial_\nu .              \tag{5}
 \end{aligned}
$$
The first two nonzero coefficients come from $2\pi^2\kappa$ and $-4\pi^2\kappa'$ respectively. The last equality uses Bianchi on $F$ and the Weyl equation and Fierz identity on $X$. In any invariant product the internal color contraction is the identity and both free fluxes act by derivations. In the physical connection metric $\kappa'$ and the last coefficient instead acquire the common factor $2l$, as required by changing the current by $\sqrt{2l}$.

For a class of nominal weight $w$ take its coordinates $\Phi_q(v)$ in the minimum-norm representative of $a_q^{w-4}I_q^{-1}v$, modulo $I_q^{-1}\mathcal N_w$. The choice of norm on the finite spaces can be made invariant under the finite symmetry group. By [Equations (1)](simple_equations.md) and Short distances (3), a unit sequence in these complements has subsequential free limits outside the free kernel. We may test them with finitely many separated probes with smallest singular value bounded away from zero. The same facts hold on a fixed torus by taking the small supports in one chart. This is sufficient to pass any homogeneous conservation or vanishing-flux relation to the free limit, normalizing all components of one tensor by a common number. All free formulae below on a quotient mean modulo that kernel.

Let $B_1=\tfrac12 X^T C P_+ X$, $B_2=\tfrac12 X^T C P_- X$. The weights through four involve only two-letter invariant tensors, each a multiple of the metric. On all the simple algebras the spin calculation of Algebra (9), or the on-shell letter count in [Operator counts](operator_counts.md), gives
$$
 \begin{array}{c|l}
  \text{weight four part} &\text{quotient including derivatives}\\ \hline
 0\ \text{charge, even under inversion}&
       2(0,0)+(2,0)+(0,2)+3(1,1)+(1,0)+(0,1)\\
 \pm2\ \text{combined, odd under inversion}&
       2(1/2,1/2)+(3/2,1/2)+(1/2,3/2).
 \end{array}                                                         \tag{6}
$$
This table specifies restrictions to the proper signed spin group. It does not assume a continuous rotation symmetry of the interacting fields. The 69 and 40 input coordinates lose respectively 24 and 16 relations. The charged vectors are spanned by the derivatives of $B_1,B_2$, and the only two-forms on the first line are the two dual parts of the curl of the neutral vector bilinear. No undifferentiated weight-three field belongs to the indicated inversion and charge sectors. The two rows remain disjoint even when $h^\vee$ is odd. For $m>4$ the two charged signs in the second row are distinct. At weight $7/2$ the charge $-1$ has spin labels $(1,1/2),(0,3/2),(0,1/2)$, once each, and $+1$ has the mirror list. The finite group multiplicities used here are the characters in Algebra following (12). They apply to the interacting quotient by convergence of the equivariant kernel projections.

Apply (2) twice to the two bilinears, taking the outer cutoff around the support of the inner one. The mixed bracket on their span $U$ is $t^\nu\partial_\nu c$ for a matrix $c$ on $U$ by (6) and irreducibility of the vector, with no unit term by charge. On the other hand the direction of $\Phi_q(J)$ is that of $S$ up to $O(P_q^C\epsilon_q)$ by Conservation (8). Let its leading coefficient there be $z_q$, nonzero for large $q$. Reflection gives $\overline z_q$ on the barred side. Normalize $U$ at $q$ and test against the two normalized bilinears in a second small ball. With both shells scaled, the leading free calculation in (5) gives, in this basis,
$$
               |z_q|^{-2}c_q=4\,1+O(P_q^C\epsilon_q).                 \tag{7}
$$
Indeed the matrix of derivative pairings is invertible for suitable tests. At separated points its off-diagonal entries are nonzero derivatives of a common multiple of $|x|^{-6}$ and the diagonal entries vanish in the free theory. The color multiplicity is $d>0$. This is the proof of Action (25), with the derivative units included in $\Phi_q$ and with the new free coefficient. Inverting the **actual** test matrix first avoids assuming a bound on $c_q$. The matrix $c_q$ is similar to $c$. Comparison of the moduli of its two fixed eigenvalues with (7) shows both are nonzero, $|z_q|^2$ converges to a positive number and the eigenvalues are the same positive real $a$. For $m>4$ the distinct charges force $c$ diagonal, so $c=a\,1$.

For completeness in the $m=4$ case one may use the last two steps of Action Theorem 4. Here are the checks on the changing schedule. The reflection exchanges the two scalars and preserves the current pair with conjugate phases. Its relation (29) there for $n_q=c_q/a-1$ therefore holds, $n_q^2=0$, with the two off-diagonal entries of equal absolute value and the diagonal entries bounded by it. The reflected Cauchy–Schwarz argument of (30) there bounds the diagonal entry and hence this off-diagonal entry by $O(a_q)+o(1)\|n_q\|$. Take a fixed shell inside the chart, split it between the eight signed half-directions and reflect across planes at distance $2a_q$ separating its pieces from the scaled pair. In a box use the opposite plane half a period away. The shell factors are uniformly bounded by Positive products, the other factor by the free four-point estimate on disjoint supports. The derivative of the two-point test after multiplying by $a_q$ has nonzero off-diagonal free limit, as above. Thus $\|n_q\|=O(a_q)$. The condition number of the change back to the fixed basis is at most $C_\eta M^\eta$, by the equal leading dilations in the two spinor bilinears and the per-step errors of Columns, imposing the ratio requirements for the two fixed weights. Hence $n=0$. This also works if the link representation in type $A_1$ is changed.

In particular we can choose the common magnitude of the currents so $a=1$. In general
$$
             \Phi_q(J)=e^{i\vartheta_q}\frac{\sqrt a}{2}
                       (S+O(P_q^C\epsilon_q)) .                       \tag{8}
$$
We use the analogous conjugate statement throughout. For any fixed input weight, the centered action in these free coordinates agrees up to $O(P_q^C\epsilon_q)$ in operator norm with $e^{i\vartheta_q}\sqrt a\,q^S/2$ and its mirror, after projecting to the free complement. To see this, use the finite separating tests for the **output**, scale the shell and the test profiles together, and take the difference with the connected free product. Each input is taken in its minimum-norm representative, the scalar cancels and (3) of Short distances applies with uniform error. The factor $a_q^{-1}$ on the shell and the two nominal weight conversions cancel. The same argument applies to a nested pair of shells. It proves a statement about running coordinates. The changing condition numbers forbid inferring exact algebra relations merely by taking the small-scale limit.

## 4. The two brackets and the stress tensor

We record the transfer of Algebra sections 3–4. The signs here use $\epsilon$ equal to the two blocks of $C^{-1}$ and $\partial_{\alpha\dot\alpha}=t^\nu_{\alpha\dot\alpha}\partial_\nu$. Work first modulo numerical fields. On $U$ the two spinor images have multiplicity one, by the weight-$7/2$ list and equivariance. For $m>4$ the barred map kills $B_1$ since charge $3$ is neither $1$ nor $-1$ modulo $m$ and the unbarred map kills $B_2$. In the $m=4$ case each kernel is a line, their intersection is zero by the already calculated mixed bracket, and their normalized small-scale limits are the corresponding free lines by (5)–(8). Use the names $\varphi,\bar\varphi$ for nonzero vectors in these kernels, $\Lambda_\alpha=Q_\alpha\varphi$, $\bar\Lambda_{\dot\alpha}=\bar Q_{\dot\alpha}\bar\varphi$. In particular $\bar Q_{\dot\alpha}\Lambda_\beta=a\,\partial_{\beta\dot\alpha}\varphi$ and its mirror holds. This reasoning does not need a priori diagonal transport at $m=4$.

For the same-chirality bracket the current is $Q_\beta J_{\mu\alpha}$. For either bracket, conservation of such a transformed current follows by moving the outer cutoff around a divergence test, as in Action (18). Its own flux is the anticommutator because the cutoff around a shell can be taken to be an outer cutoff minus an inner cutoff, and exchanging the two odd shells costs a minus. A numerical term has zero flux. The antisymmetric spin part of $Q_\beta J_{\mu\alpha}$ is a derivative of a charged scalar by (6), and can be conserved only if zero, since the free wave operator on the bilinear has a nonzero two-letter symbol. Of the symmetric part the vector term is an antisymmetric curl improvement. The remaining candidates in (6) are the spins $(3/2,1/2),(1/2,3/2)$. The spin calculation of Algebra Theorem 1 gives only the first conserved coupling in the free limit after removal of improvements, and its flux on $B_2$ is nonzero. This input is a test on a two-letter color metric. Contracting one leg gives the same matrix on each color, so the nonzero two-particle test remains nonzero for $d$ colors. For $m>4$ one uses just the allowed charge subspace of this calculation. The bracket vanishes on $\bar\varphi$ by the kernel property. Hence a nonzero remaining coupling would contradict its normalized small-scale limit. A curl has zero flux on every word because the two derivatives of the cutoff are symmetric. This proves vanishing for both same-chirality brackets. Write $\mathcal F,\overline{\mathcal F}$ for the top components $Q_\alpha\Lambda_\beta=\epsilon_{\alpha\beta}\mathcal F/2$ and its mirror. They are killed by the corresponding $Q$ or $\bar Q$.

Let $R_\mu$ be a multiple of the neutral vector bilinear. In spinor notation $R_{\beta\dot\beta}=t^\mu_{\beta\dot\beta}R_\mu$. The spinor-trace parts of $J,\bar J$ are $r\epsilon_{\alpha\beta}\bar\Lambda_{\dot\beta}$ and $\bar r\epsilon_{\dot\alpha\dot\beta}\Lambda_\beta$, as in Algebra (17). Here $r$ is a current coefficient, unrelated to the vacuum ratio $r_i$. The higher spin part of $Q R$ is nonzero by (5)–(8), so normalize $R$ to make its $J$ coefficient one. The neutral bilinear lift is scalar on its vector by irreducibility. Its small-scale coefficient in that normalization tends to a finite nonzero constant by comparing the higher spin components just normalized. Put
$$
    \mathcal C^1_{\mu\nu}=\partial_\nu R_\mu
                                  -\delta_{\mu\nu}\partial\cdot R,
    \qquad \mathcal C^3_{\mu\nu}
                                  =\varepsilon_{\mu\nu\rho\sigma}
                                                    \partial_\rho R_\sigma .
$$
Both are conserved improvements. By (6) their antisymmetric parts span the possible antisymmetric parts of the mixed current. Thus subtracting them gives symmetric conserved $\Theta,\widetilde\Theta$ from the two mixed orders after removing $a\,t^\nu$. The flux of their difference vanishes. A nonzero difference would have a nonzero normalized free limit, necessarily a linear combination of the Maxwell and Majorana conserved stress tensors by the spin computation in Algebra section 4, step 2. The first flux test on $\varphi$ kills the spinor coefficient. The second test on $\Lambda$, whose free limit contains a curvature, kills the other coefficient. Both tests carry the same metric on their two letters. The same proof rules out an unbounded free limit of $\Theta$. By (5)–(8) its limit is the sum of the two tensors normalized to translate their respective letters. This proves (3).

To specify all constants, the spin calculation now has exactly the inputs of Algebra (19)–(22). It gives
$$
 \begin{aligned}
 Q_\alpha R_{\beta\dot\beta}
    &=J_{\beta\dot\beta\alpha}-\tfrac{4r}3\epsilon_{\alpha\beta}
                                                \bar\Lambda_{\dot\beta},\\
 \bar Q_{\dot\alpha} R_{\beta\dot\beta}
    &=-\bar J_{\beta\dot\beta\dot\alpha}
                  +\tfrac{4\bar r}3\epsilon_{\dot\alpha\dot\beta}\Lambda_\beta,\\
 \bar Q_{\dot\alpha}J_{\mu\alpha}
    &= a t^\nu_{\alpha\dot\alpha}
             (\Theta+\tfrac12\mathcal C^1+\tfrac{\varsigma}4\mathcal C^3)_{\mu\nu},\\
 Q_\alpha\bar J_{\mu\dot\alpha}
    &= a t^\nu_{\alpha\dot\alpha}
             (\Theta-\tfrac12\mathcal C^1+\tfrac{\varsigma}4\mathcal C^3)_{\mu\nu},\\
 \Theta_{\mu\mu}+\tfrac32\partial\cdot R&=-\bar r\,\mathcal F/a,\qquad
 \Theta_{\mu\mu}-\tfrac32\partial\cdot R=-r\,\overline{\mathcal F}/a .
 \end{aligned}                                                       \tag{9}
$$
Here $\varsigma$ fixes which part of the two-form is self-dual in the chosen orientation. Indeed comparison of the mixed action on $R$ with its free limit first fixes the $-\bar J$ coefficient and the difference and equality, respectively, of the coefficients of $\mathcal C^1,\mathcal C^3$ in the two orders. Absence of the two opposite dual parts then fixes the displayed halves and quarters. Contracting the spinor trace uses $\sum_\mu t^\mu_{\alpha\dot\alpha}t^\mu_{\beta\dot\beta}=-2\epsilon_{\alpha\beta}\epsilon_{\dot\alpha\dot\beta}$. Applying $Q$ again to $Q R$ fixes the $4/3$ using the already proved same-chirality bracket. In the mixed action the trace terms supply the $\delta_{\mu\nu}\partial\cdot R$ missing in $\mathcal C^1$, which gives $\mathsf p_\nu R_\mu=\partial_\nu R_\mu$ as classes. These deductions use only the restricted representations, the limiting free tests and the spin identities. A continuous rotation action has not been assumed.

The two scalar terms of the mixed current are multiples $\mathfrak m,\widetilde{\mathfrak m}$ of $t^\mu$ by symmetry. For equality take a translation-invariant extension of the two-current function to the diagonal using Positive products in a chart. The divergences in the first and second index of this difference-coordinate distribution are supported at zero. When expressing both in the difference variable, the sign of reversing the odd factors cancels the sign of differentiation on the second argument. The two order-zero coefficients are therefore the two fluxes with the same convention. Apply the other divergence to both. Commutation of distributional derivatives at order one in derivatives of the delta gives
$$
              \mathfrak m\, t^\nu\partial_\nu\delta_0
                     =\widetilde{\mathfrak m}\, t^\nu\partial_\nu\delta_0 .
$$
This is the local proof of Algebra (23a)–(23b), valid also in a small chart of the torus. In particular the two coefficients agree, independently of the extension on the diagonal. The possible scalar correction to the mixed action on $R$ is proportional to their difference by the calculation in Algebra (37a), using the scalar traces of (9) before centering. It is zero. No nonvanishing assertion for $r$ or for the trace anomaly has been needed so far.

## 5. Comparing a current shell in the two spins

Use the representatives of (9), with any common additive constants. First $\mathfrak D_i$ kills the weight-four null directions. By [Equations (6)–(8)](simple_equations.md) a basis for them is obtained as limits of exact microscopic equations and profile identities minus scalars and remainders. One can take the charge and inversion projections of the identities since both backgrounds obey the same rule. The exact identities on profile one hold in both systems. For the remaining arrays use (6) there with $w_*=4$, with the same proof for the bounds on the extracted scalar at each step by distinguishing the last linear operation before extraction. In the notation of Periodic comparison (5), one may take
$$
           k_s^{(N)}\le C_\eta (1+x_s M_{0,s})^C M_{s,N}^{-1/20}
$$
with the bound at a step understood also at its immediate input, absorbing $L_{s+1}^{1/20}$ in the polynomial. They tend to zero at fixed $s$. The common scalars cancel and the leftover scalar differences tend to zero by Periodic comparison (6). This proves the null assertion, and profile derivatives vanish directly. In particular the argument includes the contractions from putting the equation inside a second letter at the same site.

In a small ball take the pair $\bar J_{\nu\dot\alpha}(\partial_\nu\phi_z)J_{\mu\alpha}(\chi_z)$ as in section 2, with $a_q$ sufficiently small. Use the spin trivialization of that ball. Its value in $A$ is $\mathfrak m t^\mu_{\alpha\dot\alpha} a_q^4$ by (2). In $P$ take $1-\phi_z$ as the test for the divergence instead. This is allowed **only** because the current is a color singlet and its spin is periodic along every cycle. Its support is disjoint from the inner field. Conservation in $w_P$ makes the value zero. The two evaluations use the same local bare fields for both orders of the limit. Hence
$$
 a_q^{-4}\int_{\rm box}dz\ \mathfrak D_i
    \big(\bar J_{\nu\dot\alpha}(\partial_\nu\phi_z)J_{\mu\alpha}(\chi_z)\big)
             =-r_i\mathfrak m\, t^\mu_{\alpha\dot\alpha}
                                                   \mathcal V_i^{\rm phys}.   \tag{10}
$$

We justify the use of the output class of section 2 in this **uncentered** comparison. Choose the same tuning as there for the Taylor coefficient of order zero. There is no inner subtraction $d_2$ since $7/2$ is the lowest odd weight. One has $\theta_{12}=5-3\eta$. Consider the residual pair minus the one-label subtraction. On the levels $s\le q$, with the two outer factors and the normalization $a_q^{-4}$ of (10) restored, the needed per-root bound is
$$
    C P_q^C M_{0,q}^{4+2\eta}
                  \big(M_{s,q}^{-5+3\eta}+M_{s,q}^{-7+2\eta}\big).      \tag{11}
$$
Use (4)–(5) of Local generation for the connected array and the two separate arrays, absorbing adjacent-step constants in $P_q^C$. For the scalar extraction use the same bounds on the input, once, before placing its numerical part. An arbitrary constant at the final subtraction can be discarded. For a winding difference originating on one of the two unjoined arrays at $s$, the other factor at its eventual join $t\le s$ costs $P_q^C M_{t,q}^{-7/2+\eta}\le P_q^C M_{s,q}^{-7/2+\eta}$ before propagating the changed factor by Periodic comparison (3). This gives the second term of (11) also for these different input levels. For $s>q$ the unscaled polynomial estimates of Columns with the derivatives of the shrinking profiles cost at most $(x_s M_{0,s})^C$. The same is true with all outer factors, since $M_{0,s}\ge M_{0,q}$. The bound (11) tends to zero at each fixed level, with an overall polynomial majorant at the level $s$. Thus Periodic comparison (5)–(6) applies.

The coefficients can be chosen at a single grid center at each $q$ before translating (10). In fact for either spin a translation of a separated product of uncorrected bare stencil sums by a fine grid step translates its profiles with the indicated spin laws. In the limit the centered $A$ values are continuously translation covariant. For the difference of a neutral one-point field the common singleton scalar cancels, so the same translation law holds for $\mathfrak D_i$. For the two odd fields there is no singleton scalar, and their supports are disjoint. This proves the translation statement directly for the comparison. Thus the integrated one-label test is exactly profile one. In the extraction of (2), the terms of positive Taylor order acting on $g$ are derivatives of the final profile and integrate to zero on the torus. Equivalently use the integrated identity with $g=1$ and no Taylor expansion, where the periodic shell is chosen separately around each point. The class of the output converges in the finite-dimensional quotient by the fixed separating tests in section 2. The preceding null assertion allows $\mathfrak D_i$ to be applied to that limit. Consequently the left side of (10) is
$$
       \mathfrak D_i\big(O(\bar Q_{\dot\alpha}J_{\mu\alpha};1)\big)+o(1)
       =a\sum_\nu t^\nu_{\alpha\dot\alpha}
                               \mathfrak D_i(\Theta_{\mu\nu}(1))+o(1).
$$
Here the output uses its **class**, so the number in (2) has not been added a second time. Independence of the four matrices $t^\nu$ proves (4), including its sign.

The argument identifies the difference of the means of the stress tensor using the *same* normalization in the two spin structures. It does not identify the derivative of the fitted coupling with a dilation, exclude isolated zeros of the ratio or prove that $e_i$ tends to zero.

## 6. One independent normalization check

[The exact script](check_simple_flux.py) evaluates the unit-sphere moments against the 24 normalized $D_4$ roots in spacetime. Their degree-four moments are exactly $(\delta_{ij}\delta_{kl}+\delta_{ik}\delta_{jl}+\delta_{il}\delta_{jk})/24$. Together with the order-two moments they suffice for both sphere integrals in Free flux section 1. The result on curvature is compared on the entire kernel of the first Dirac-jet equation, including the direction and sign of each derivative. The script checks the resulting supermatrices on eight complex null momenta, all four polarizations at each momentum and all sixteen ordered brackets. It also checks the charge distinction and exponents used above. This checks the normalization and selected finite implications of the proof.
