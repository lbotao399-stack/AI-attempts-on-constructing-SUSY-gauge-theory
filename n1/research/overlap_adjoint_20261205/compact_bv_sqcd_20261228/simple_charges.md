# The forward cone and the physical supercharges at simple color

## 1. Result

Use the selected physical four-space functional of [Vacuum energy](simple_energy.md), [Translations](simple_translations.md) and [Sign](simple_smooth.md), under all their hypotheses. Use the same parent revision as Start. The argument below transfers [Cone sections 1–5](../overlap_forward_cone_dec26.md) and its [scope review](../overlap_forward_cone_scope_review_dec26.md) directly to **all** the physical local fields. There is no projection to the current multiplet in this transfer.

Let $\mathcal H_{\rm sep}$ be the completion in the positive time reflection form of the span of products of local fields with pairwise disjoint compact supports in open positive time, including the empty product. The following hold.

* All separated products are invariant under the four odd actions in the Ward sense
$$
          \omega_\infty(\mathsf q_\alpha W)=
                       \omega_\infty(\bar{\mathsf q}_{\dot\alpha}W)=0.       \tag{1}
$$
In particular the numbers $c(v)$ of Flux (2) vanish. The actions on centered fields need no added unit.
* The translation generators $H,\mathbf P$ on $\mathcal H_{\rm sep}$ have joint spectrum in $E\ge|\mathbf p|$. For $a$ of Flux (3) there are two closed operators $Q_\alpha$ and their true Hilbert adjoints $Q_\alpha^*$ such that on $D(H)$
$$
  \{Q_\alpha,Q_\beta\}=\{Q_\alpha^*,Q_\beta^*\}=0,\qquad
  \{Q_\alpha,Q_\beta^*\}
          =a\left(H\,1+\sum_{j=1}^3\sigma_j P_j\right)_{\alpha\beta}.
                                                                    \tag{2}
$$
Here $\sigma_j=i t^j S^T$ on the plus block, $t^\nu=\gamma_\nu C^{-1}$ and $S=C\gamma_4$. The operators act by the local fluxes on a common invariant core, annihilate the vacuum and commute with translations. The common kernel is exactly $\ker H$. Multiplication of the $Q$'s and their adjoints by $\sqrt{2/a}$ gives the conventional coefficient two.

These are conditional interacting statements for any fixed simply connected compact simple group of the indicated construction. Only the signed permutation symmetry, coordinate reflections and local flux identities are needed, without assuming a rotation-invariant vacuum. The space and the domain are important. We do not here equate unsmeared limits of partial spatial integrals with these operators.

## 2. Preparation

Call a product of component fields and any of their derivatives at distinct points a word. Take finite linear combinations, usually of definite parity. Scalar multiples of the identity are allowed and count as zero fields. Smoothness and the uniform estimates (1) of Sign on such words follow for the full list by Translations section 6. The bound in terms of the **least** separation holds on all translates of each finite list. A word at positive times gives a vector $[E]$ by positive smooth approximations to point masses. Indeed all inner products of the approximants converge by that smoothness, including the squared norms, since opposite halves are strictly separated. Conversely, integrals of such vectors approximate compactly supported separated words by Riemann sums in norm. Thus the point domain $\mathcal D$ spans a dense set in the stated Hilbert space.

Use $\mathcal R$ for the antilinear time reflection, reversing the order of a product. The form is $\langle[E],[F]\rangle=\omega_\infty((\mathcal R E)F)$, linear in its second variable. For time translation by $t\ge0$, $T_t$ is symmetric on representatives. It is a contraction there. For $t>0$ iterate
$$
          \|[T_t E]\|^2\le\|[E]\|\,\|[T_{2t}E]\|
$$
using the uniform bound on the translated norms from Sign. This proves also independence of zero-norm representatives. Spatial translations give unitaries. Strong continuity follows on the point domain by the same smooth pairings and then on the completion. The semigroup and joint spectral theorems give strongly commuting self-adjoint generators
$$
         [T_{t,\mathbf y}E]=e^{-tH-i\mathbf y\cdot\mathbf P}[E],
          \quad H\ge0,\qquad
         [\partial_4 E]=-H[E],\quad [\partial_j E]=-iP_j[E] .        \tag{3}
$$
Smooth pairings of all differences give the norm derivatives of each order by taking the mixed difference on the two sides of the norm. Thus $\mathcal D$ is stable under these derivatives. The same reasoning works with any oriented coordinate axis as time.

On these formal point words before passage to the quotient, the odd actions of [Flux](simple_flux.md) apply to individual fields in the signed product rule, and do not increase the **number** of fields. A possible constant in a local action only lowers this number. The point formulas follow from the smeared ones by taking the supports small inside fixed shells and using smoothness. We include the constants until (1) is proved. On all words the mixed anticommutator is $a t^\nu\partial_\nu$ by Translations (1), and the same-chirality brackets vanish. Reflection gives, with the index convention of Cone (6),
$$
       \mathsf q_\alpha(\mathcal R E)
          =(-1)^{|E|}\mathcal R\left(
                 \sum_{\dot\beta} S_{\alpha\dot\beta}
                              \bar{\mathsf q}_{\dot\beta}E\right).    \tag{4}
$$
Indeed reflect the defining shell. The vector sign in the reflected current cancels the derivative sign and moving the odd shell past the reflected word gives the displayed parity. The other identity follows with the two blocks exchanged since $S\bar S=1$. No transformation formula on a higher color tensor besides its physical reflection is used.

## 3. The Ward identity for words in a hyperplane

A word is thin in direction $b$ if its points have constant $b$ coordinate. Derivatives normal to the plane are permitted. We show (1) for every coordinate direction by the argument of Cone Theorem 1. Even words follow by parity. Let $W$ be an odd word in time zero with points of bounded radius. The case in any other coordinate plane follows by signed permutations and translations.

Take a real smooth spatial cutoff $\phi_R(\mathbf x)=\phi(\mathbf x/R)$ equal to one on the ball of radius $2R$, zero outside $3R$, and an even smooth probability density $\psi$ on the unit ball. Let
$$
 \overline W_R=\int R^{-3}\psi(\mathbf y/R)T_{0,\mathbf y} W\,d^3y,
 \quad
 B_R(t)=R^3\|[T_{t/2}\overline W_R]\|^2,\qquad
 A_R(t)=R^{-3}\sum_\alpha\|[J_{4\alpha}(t/2,\phi_R)]\|^2 .
$$
The last profile denotes spatial smearing at the stated time. The two bounds needed here are
$$
 \begin{split}
       A_R(t)&\le C_\epsilon(R^{-2/5+\epsilon}+R^{-2}t^{-2-\epsilon}),\\
       B_R(t)+\widetilde B_R(t)&\le C_{W,k}(t^{-K}+R^3t^k)
                          \quad\big(0<t\le1/(2k-1)\big) ,             \tag{5}
 \end{split}
$$
where $\widetilde B_R$ uses $\mathcal R W$, $K\ge1$ is an integer independent of $k$, and $R\ge1$. For $A_R$ use Sign section 4 with the central cylinder of time half-width $t/2$ and spatial radius one as in Cone Lemma 2. The unweighted outward flux is zero by the selected $e=0$. Replacing the autocorrelation weight by its value at zero on the cylinder costs $C_\epsilon R^{-2}t^{-2-\epsilon}$ since the difference vanishes quadratically in the spatial radius. The near spatial integral from $t/2$ to $t$ has that same bound. In the far integral use $\min(t,R^{-4/5})$ as the splitting point in Sign. This proves the first bound, also for the opposite current by the reflection formula.

For the second bound put $G(s,\mathbf z)=\omega_\infty((\mathcal R W)T_{s,\mathbf z}W)$ and $\Psi=\psi*\psi^\vee$. Then
$$
       B_R(t)+\widetilde B_R(t)
            =\int\Psi(\mathbf z/R)
                         (G(t,\mathbf z)-G(-t,\mathbf z))\,d^3z .
$$
The sign is from exchanging two odd words. On a fixed ball covering every possible spatial coincidence the integral is $O(t^{-K})$ for some $K$ by Sign (1), regardless of $k$. Elsewhere, after a smooth spatial split, it is a smooth odd function of $t$ with $j$th derivative bounded by $C_jR^3$ for every $j$. Consider the polynomial
$$
           p_k(x)=x\sum_{l=0}^{k-1}((1-x^2)/2)^l
                  =\sum_{j=1}^{2k-1} b_j x^j .
$$
Here $p_k(x)/x\ge1$ on $[0,1]$ by continuity, $\sum_j b_j=1$, and $\sum_j b_j j^r=0$ for every odd $r<k$ by $p_k(e^{-u})=1/\cosh u+O(u^k)$. Apply the first inequality by spectral calculus at $e^{-tH}$ to each norm square. It bounds the sum at $t$ by its linear combination at $jt$ with weights $b_j$. All low odd powers in the far integral cancel, proving (5). The same polynomial will suffice for the flux.

Translation invariance permits replacing $W$ by $\overline W_R$ in the expectation of the total odd action. With the cutoff equal to $\phi_R$ on the slab $|s|<t$ and zero beyond it, smooth approximation and conservation give
$$
     \omega_\infty(\mathsf q_\alpha W)
        =\omega_\infty\big((J_{4\alpha}(-t,\phi_R)
                 -J_{4\alpha}(t,\phi_R))\,\overline W_R\big)+h_R(t).
$$
Here $h_R$ is the integral over the slab of the spatial current on the gradient of $\phi_R$ in the same expectation. It is odd and smooth in $t$, with derivatives bounded by $C_j R^2$ on $|t|\le1$ for $R$ sufficiently large, using the fixed separation from the spatial boundary. Reflection at the two midplanes bounds the time terms by $C(A_R(t)(B_R(t)+\widetilde B_R(t)))^{1/2}$. Use the identity at times $j\tau$ with weights $b_j$ and choose $\tau=R^{-1/(5K)}$, $k\ge15K$. Then the $B$ sum is $O(R^{1/5})$, $A_R=O(R^{-2/5+\epsilon})$, and the odd remainder is $O(R^2\tau^k)$. This proves (1) on thin words, with the same proof for the barred actions. In particular the possible singleton constants of every weight are zero, since a one-point word is thin.


## 4. From thin words to the full cone

Here we use the positivity and induction of Cone Proposition 1 and Theorem 2. Details of the spectral support argument are included because positivity of a quadratic form on a small domain by itself need not constrain the full spectral measure.

Suppose a collection $\mathcal E$ of positive-time words is linear, closed under the two actions, all derivatives and nonnegative time translations, and that (1) holds on $(\mathcal R E)F$ for $E,F\in\mathcal E$. Then (4) and the graded product rule give
$$
       \langle [E],[\mathsf q_\alpha F]\rangle
         =\left\langle-\sum_{\dot\beta} S_{\alpha\dot\beta}
                                      [\bar{\mathsf q}_{\dot\beta}E],
                                                          [F]\right\rangle .
                                                                    \tag{6}
$$
If $[F]=0$ choose $E=\mathsf q_\alpha F$. This proves well-definedness of the action and likewise of the opposite action. Equations (3)–(4) give (2) on these vectors with the displayed formal adjoint, using $t^4 S^T=1$. Testing a normalized linear combination of the $Q_\alpha$ yields
$$
      0\le \|Q_\xi v\|^2+\|Q_\xi^\dagger v\|^2
                      = a\langle v,(H+\mathbf n\cdot\mathbf P)v\rangle
$$
for every real unit vector $\mathbf n$ by the two-component Pauli identities. Write $\mu$ for the spectral measure of $H,\mathbf n\cdot\mathbf P$ at such a $v$, in variables $E,p$. We can insert any polynomial in $E,p$ times a finite linear combination $h(E)$ of the functions $e^{-tE}$, $t\ge0$, into $v$. For signs $\pm$ insert $(E\mp p)p^j h(E)$ and add the resulting inequalities. Then
$$
          \int E p^{2j+2}|h(E)|^2\,d\mu
                        \le\int E^3 p^{2j}|h(E)|^2\,d\mu .
$$
This holds for interval indicators by approximation, using all finite moments from (3) and density of polynomials in $e^{-E}$ on its compact range. On $[c,c']$ with $c>0$ iteration bounds the $2j$th moment for $E\,d\mu$ by $(c')^{2j}$ times its mass. Thus $|p|\le c'$ there. Countable intervals give $|p|\le E$ for $E>0$. On $E=0$ take $h=e^{-tE}$ as $t\to\infty$, using $1+p$ and $1-p$ in each inequality. This gives both $\int_{E=0}p|1\pm p|^2d\mu=0$, so $p=0$ there. A countable dense set of directions gives support in $E\ge|\mathbf p|$. Denote the spectral subspace for this closed cone by $\mathcal H_c$.

In particular all positive-time words with a common value of one spatial coordinate belong to $\mathcal H_c$. Their reflected products are thin for that spatial axis. Normal derivatives do not move the points. This verifies all the hypotheses on $\mathcal E$ above.

Now assume every positive-time word with at most $m$ letters belongs to $\mathcal H_c$, counting here one local insertion of any weight as one letter. The assertion holds for $m=0$. We show (1) for at most $2m+2$ insertions. It suffices to handle points of strictly increasing times by graded interchange and continuity. Keep all other coordinates fixed except for gaps $u_j=x_{j+1,2}-x_{j,2}$ in the second coordinate. The Ward expectation and all its derivatives vanish at $u=0$ by section 3. At the cut after position $j$, a change in $u_j$ translates the whole right subword. If either side has at most $m$ fields, the Ward expectation and all its derivatives are real analytic in this one variable. In fact put the time origin strictly in the gap. The terms are scalar products between reflected left and right states, after the local actions and derivatives, with a factor $e^{-sH-iu_jP_2}$ for some $s>0$ taken from the time gap. A state in $\mathcal H_c$ stays there on undoing the small time translation since $e^{-sH}$ is injective and commutes with the cone projection. Thus the joint measure for the pairing has cone support, giving analyticity for $|\operatorname{Im}u_j|<s$.

The only unaccounted cut has $m+1$ on both sides. Start with this variable when it occurs. With all other gaps zero, each side separately has constant second coordinate, so the preceding thin-plane consequence gives the same analyticity there, including derivatives. Analytic continuation in the chosen variable preserves the vanishing of **all** derivatives along that line. Open the remaining gaps one by one, with the later ones zero, using the smaller side for each step. This proves (1). Now take $\mathcal E$ with at most $m+1$ positive-time fields. Their reflected products have at most $2m+2$, and the local actions preserve this length bound even when the weight changes. Equation (6) and the spectral argument give $\mathcal H_c$ for these states. Induction proves both assertions on the whole point domain. Density and closedness give the cone on $\mathcal H_{\rm sep}$, and integration gives (1) on all disjoint smooth tests.

## 5. Operators, adjoints and domains

On the full point domain define $Q_\alpha^0[E]=[\mathsf q_\alpha E]$ and $B_\alpha^0$ by the right-hand side of (6) before pairing. They are densely defined and formal adjoints, and
$$
         \|Q_\alpha^0 v\|^2+\|B_\alpha^0v\|^2
                                      \le 2a\|H^{1/2}v\|^2 .        \tag{7}
$$
The point domain is a core for every power of $H$. Indeed applying $e^{-tH}$ for $t>0$ to a norm approximation in this domain gives convergence for any such graph norm, and $t$ can then decrease to zero on a given vector in the domain of that power. The two closures $Q_\alpha,B_\alpha$ consequently contain $D(H^{1/2})$ in their domains and satisfy (7) there. The equality with the momentum term, preceding (7), extends by the form bound too.

One has $B_\alpha\subset Q_\alpha^*$. For $u\in D(Q_\alpha^*)$ test the adjoint against the point domain and use commutation with the heat operator there. It follows that $Q_\alpha^*e^{-tH}u=e^{-tH}Q_\alpha^*u$. But $e^{-tH}u\in D(H^{1/2})$ is in the domain of $B_\alpha$ for $t>0$. Taking $t\downarrow0$ proves equality by closedness. Spatial translations and time heat operators commute with both closed operators on their respective domains by graph closure. Hence their graphs reduce the spectral functions of $H$ on the two copies, by the spectral theorem applied to any one heat operator at $t>0$. In particular each charge takes $D(H^{s+1/2})$ into $D(H^s)$, $s\ge0$. This can be checked first on bounded spectral windows and then by (7) and monotone convergence. Thus all quadratic products in (2) are defined on $D(H)$ and are continuous for the $H$ graph norm. Each relation extends from the point core, including the relation with two adjoints by the mirrored same-chirality relation on that core.

The kernel of all the charges contains $\ker H$ by (7). If all vanish on a common domain vector, pairing against (2) on the core and tracing gives orthogonality to the range of $H$ on the core, hence membership in $\ker H$. The cone shows that these vectors are invariant under all translations. The representation is nontrivial by the nonconstant mass two-point function of Running (3). If all charges were zero, (2) would force $H=\mathbf P=0$ and separated time translates of such pairings would be constant.

In particular the state complex of [Rigid ghosts](physical.md), section 2, now applies on this entire space with the coefficient in (2), after the indicated convention change. It is the physical global supersymmetry algebra that enters this deduction. A finite lattice action still has the [master defect](bv.md), and passing a particular microscopic antifield insertion to this continuum algebra would require control of its own subtractions.

[Finite checks](check_simple_charges.py) test the odd-time cancellation, spectral inequalities, analytic induction order and adjoint conventions. They do not verify the existence or regularity of the continuum product limits.
