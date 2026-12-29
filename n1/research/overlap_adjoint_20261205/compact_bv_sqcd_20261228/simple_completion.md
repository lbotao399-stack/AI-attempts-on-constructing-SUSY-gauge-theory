# Completed products and the same physical charges

## 1. Precise approximation statement

Assume [Local generation](simple_generation.md), [Positive products](simple_positive.md) and [Equation contacts](simple_contacts.md). We use the argument of [Coinciding words sections 2–5](../overlap_schedule_coinciding_words_dec26.md) at the revision of Start, with the changes below. For the charge and outer surface results use also the hypotheses of [Charges](simple_charges.md) and [Rotations](simple_rotations.md). These results are conditional and concern the same selected physical products with the same scalar correction.

By a product mean a finite product of completed factors $T(F_I)(h)$ with smooth compact joint profiles and disjoint closures of their separate supporting open sets. Internal coincidences are unrestricted. A word has only single-field factors on disjoint supports. These products have the positive reflection form of Positive products, including for derivatives of profiles and arbitrary finite linear combinations. The order is the field order. For a product $P$ supported in an open set $\mathcal U$ with compact closure in positive time take any finite list of products $W_j$ in positive time at positive distance from $\mathcal U$. For every $\epsilon>0$ there is a linear combination $E$ of words supported in $\mathcal U$, of the same total parity when $P$ is homogeneous, with
$$
                    \max_j\|[(P-E)W_j]\|<\epsilon .                  \tag{1}
$$
One can require only the fields of weight at most $W_G$ of Local generation (1). The unit is allowed in the span. We need only one reflection plane at a time. A simultaneous statement for finitely many coordinate planes also holds when parallel planes are separated by integer multiples of the bottom mesh, with the hypothesis on supports in each appropriate positive half.

It follows in particular that the positive completion of **all** the physical products is $\mathcal H_{\rm sep}$ of Charges. A separated null relation is still a null relation beside arbitrary completed exteriors a positive distance away. This conclusion concerns the states and the use of an exterior. It does not say that a null relation can be erased *inside* a coincidence. There one needs the normal derivatives and numbers in Equation contacts (1).

## 2. Removing a complete coincidence

We give the bounds in the notation of Local generation section 2. Put $H=M_{0,q}$, with $q$ interior, and $\eta=1/100$. For each fixed $C$, $P_q^C$ and $M_{q',q}^C$ there are at most $H^\eta$ eventually. Constants in powers of $H$ below are kept independent of a later high order $b$ used for tuning. Thresholds and constants in powers of $P_q$ and $M_{q,s}$ may depend on $b$.

Consider a factor of $m$ fields at fixed references and weights, with product profiles $\varphi_{i,o}(x)=\varphi_i((x-o)/a_q)$ in a fixed scaled ball. Let $r$ exceed all the fixed test orders of Columns on sublists of the original factor. Allow $\|\varphi_i\|_{C^r}\le H^r$. For each nonempty subset $A$ choose a probability profile $\psi_A$ with the scaled supports pairwise disjoint and at positive distance from that ball. In the **exponent** of the generating prescription for this factor, include
$$
              -\eta_A\big(O^{[q]}(E_q d_A;\psi_{A,o})+N_A\big),
                                                                    \tag{2}
$$
where $\eta_A$ is the ordered product of sources for the subset. We use the source and reflection order signs of Positive products. The thin field in (2) counts as $|A|$ positions for source weights. It is a single label on a disjoint support. Call the top coefficient after these subtractions $X_o$. In its expansion, the original full completed product occurs with coefficient one. Every other term is a product of singletons and numbers from (2) with an original completed factor of strictly smaller size. In particular we need no joint counterterms pairing the new fields with the original ball.

**Above $q$.** Let $D_s(A)$ be the remaining array in the exponent at level $s$, after numerical extraction. If $|d_A|\le H^{C_1}$ with $C_1$ independent of $b$, then for $s\ge q$
$$
                  |D_s(A)|\le H^{C_2} M_{q,s}^{C},                  \tag{3}
$$
with $C_2$ independent of $b$. For the original factor use the estimate of Columns section 5 with its fixed weights, including any sublist having internal coincidences. A physical profile norm there costs at most $C H^{2r}$ per input times the harmless scale factors. For a new thin field use the ordered inverse from $q$, which costs $P_q^C M_{q,s}^C$ times $|d_A|$. Divide every coefficient by $H^{C_0|A|}$ with $C_0$ chosen from these **two separate** bounds. This changes no recursion constants since the pieces use disjoint subsets. The hatted bounds now cost only $P_q^C M_{q,s}^C$ before using the cover. Every occurrence joining a new field to another group has the gain from the scaled separation as in Short distances section 2, even if positions internal to the original group meet. Above the crossover $K_0=O_C(1+\log\log x_q)$ the exponential pays the powers. At the remaining levels the loss is at most $P_q^C$. This gives (3) with $C_2=m C_0+1$. Keeping the normalization by $H^{C_0|A|}$ outside the cover estimate is essential for this independence of $b$.

**Tuning.** For integer $b\ge4$ set $b_A=b$ in even parity and $b+1/2$ in odd parity, and $\theta_A=b_A+1-\eta$. At $q$ root the arrays of the group at $o$, using the address and diameter weights of Local generation. Below $q$ use the ancestor, with no child count. Its (4) gives the exact recursion on a subset with forcing bounded by $P_q^C$ times the sum over nontrivial partitions of products of the corresponding proper arrays. We can make
$$
       \ell_{b_A}(D(A))=0,\qquad
          |d_A|\le H^{C_3},\qquad |D_s(A)|\le H^{C_3} M_{s,q}^{-\theta_A}
                                    \quad (s\le q)                   \tag{4}
$$
with $C_3$ independent of $b$.

Indeed the map from a single $d_A$ through weight $b_A$ to its tuning reading is invertible with norm of the inverse bounded by $H^\eta$ eventually. Use the one-label calculation in Local generation (5)–(6), **before** taking an equation quotient. At $q'$ the array of a unit vector $d$ with no forcing has size at most $P_q^C(M_{q',q}^{-\theta_A}+|\ell_{b_A}(d)|)$ by the backwards tail formula there. The free polynomial evaluation is invertible on the full list up to weight $b_A$ with translations by $\psi_A$ triangular with unit diagonal. Thus for some coordinate of weight $u\le b_A$, writing $R=M_{q',q}$, one must have
$$
   c\le P_q^C(R^{u-\theta_A}+R^u|\ell_{b_A}(d)|
                                          +R^{-3}+R^{u-2b_A}).
$$
This proves the required bound after increasing the threshold. In applying this input, $d_A$ ranges over the tensor coordinates with derivatives realized in polynomial jet coordinates as in Local generation. Its dimension is that of the single-root tests. The argument uses no injectivity of the separated correlator of an equation field.

Now go in increasing subset size. The new variable $d_A$ occurs only linearly in $D(A)$, and its own singleton transport has zero forcing. All other terms are known from smaller sets. Use (3) for the starting array without this new variable. The sum of the $\theta$'s of the pieces of a nontrivial partition exceeds $\theta_A$ by at least $\eta$. Thus the forcing below $q$ is bounded by $H^{m C'_3+\eta}M_{s,q}^{-\theta_A}$ using the previously chosen constants $C'_3$. Local generation (5) and its estimate for $\ell$ cost at most additional factors $P_q^C$. The single-label inverse then gives a bound by a fixed power of $H$ independent of $b$. Iterating on the fixed $m$ proves (4).

**Scalars and reflections.** Choose $N_A$ at finite period and cutoff so that in the exponent the entire scalar for this subset cancels. Include all levels, its ordinary diagonal Taylor subtractions and the final translation correction of Positive products (8). Odd scalar coefficients vanish. These numbers have limits after subselection at fixed $q$ for the fixed finite shapes. For the original factors the subtracted remainders are summable by Columns section 5. The separated thin additions use (3) and the short cover, and the earlier levels form a finite sum at fixed $q$. Their root sums are over the supports enlarged by the paid cover. This gives bounds independent of the period for these fixed choices, including the upper bounds on $d_A$. This suffices to take convergent subsequences. We do not need individual finite scalar contributions to vanish.

With several reflected copies at finite cutoff choose the actual reflected and translated images of (2), including the numbers. The numerical terms of a subset within one such group are functions only of that subset. Thus on the filled array their total exponential is exactly one before taking limits, as in Coinciding words (16a). This uses the reflection sign for the source order and the order of all odd fields. One may translate the whole configuration first to a plane of links in the bottom mesh. In the simultaneous version the given separations ensure that this can be done in each coordinate once for all the planes. The finite estimates are then made for each target reflection separately with common tunings.


## 3. Norm bound and induction

In the reflected-cell estimate take a group for the original small ball and all its thin additions in each cell. Use separate groups for the fixed completed exterior factors. The latter have their original radii and within-group estimates of Positive products section 4, with disjoint margins between the groups. For each nonempty subset $A$ of the small group use in the marked norm the weight
$$
 \Omega_s(A)=
 \begin{cases}
     \rho^{|A|}M_{\max(s,l_0),q}^{\theta_A-\eta/2},&s<q,\\
     (\rho M_{q,s}^{-C-1})^{|A|},&s\ge q,
 \end{cases}
                  \qquad \rho=H^{-C_4}.                            \tag{5}
$$
Here $l_0$ is a fixed sufficiently late level. These weights multiply in the required direction for joins by the inequality on the $\theta$'s. By (3)–(4) the additional within-group terms cost at most
$$
        \rho H^{C_7}
             \big(M_{s,q}^{-\eta/2}\ \text{below }q\text{ down to }l_0,
                       \quad M_{q,s}^{-1/2}\ \text{above }q\big)
$$
with the first factor alone enough below $l_0$. In particular $C_7$ can be chosen independently of $b$. Take $C_4=C_7+2$. The group sum is inside the supremum over roots, with the number of cells met paid by one cover reserve as in Positive products. The smallness conditions for the nonlinear recursion hold with this new group. The weight loss in a step touching $k\ge2$ groups is at most $L_{s+1}^{C k}$, with $C$ now allowed to depend on $b$. Their cover gain is $e^{-c(k-1)M_{0,s}^{19/20}}$, which absorbs the loss beyond $l_0$ by increasing $l_0$ after fixing $b$. For earlier levels use their fixed bounds. Thus the multiple-group recurrence in Positive products (5) and the scalar estimate following it hold here with the actual variable ratios. The within-group numerical terms were canceled in section 2. Use the same vacuum estimate and filled norm bound (6)–(7) there. Restoring the top weight in (5) costs at most
$$
                 C H^{m C_4} M_{l_0,q}^{-\theta_{\mathbf m}+\eta/2}
                    \le C H^{C_5-b},                              \tag{6}
$$
where $\mathbf m$ is the set of $m$ original positions and $C_5$ is independent of $b$. In the norm calculation the two reflected copies give this weight twice before taking the square root. The fixed supports and the supporting ball can be chosen a positive distance from the plane. This proves $\|[X_o W_j]\|\le C H^{C_5-b}$ for each prescribed exterior. The proof of (6) used only the fixed-list integration and reflection estimates, including coincidences in the other groups. It did not require those groups to belong to the closure of the separated words.

To pass to a joint test $h$ of the $m$ positions, use the smooth partition of Coinciding words section 4. A cutoff to the complete diagonal neighborhood is
$$
      \chi_q(x_1,\ldots,x_m)=
         \sum_o\chi((x_1-o)/a_q)\prod_{i>1}\widetilde\chi((x_i-o)/a_q)
$$
with $\sum_{n\in\mathbb Z^4}\chi(y-n)=1$ and $\widetilde\chi=1$ on the closed unit enlargement of the support of $\chi$. At most $C H^4$ centers occur on the compact support. On each such box expand the scaled joint test with cutoffs into tensor Fourier modes. Its coefficients are bounded by $C_k(1+|n|)^{-k}$ for every $k$, uniformly in $q,o$. Frequencies above $cH$ cost $O(H^{-1})$ in the norm with the fixed exteriors by the finite seminorm estimate of Positive products, taking $k$ sufficiently large. The other $O(H^{4m+4})$ modes including centers have the profile bounds used in section 2, for small fixed $c$. Thus (6) lets us remove the term $X_o$ at total error $o(1)$ by fixing $b>C_5+4m+5$ **before** taking $q$ large. All remaining terms have only factors of size smaller than $m$ for $m\ge2$. For fixed $b$ the extra shapes remain inside $\mathcal U$ for large $q$.

On the support of $h(1-\chi_q)$ some point is at least $a_q$ from the first. Joining points of distance less than $a_q/m$ then leaves at least two components. At fixed $q$, localize smoothly with positive separation between these components, and approximate in the required seminorm by finite sums of tensor tests preserving a smaller margin. The starting prescription factors there by the sublist rule of Columns and Positive products (8). This replaces the factor by products of smaller completed factors. Use induction on the maximum size, replacing one factor at a time in disjoint neighborhoods beside the other actual factors and the finitely many exteriors. The norm control at each step is just (6) and the fixed seminorm estimate. This proves (1) with words of arbitrary finite weights. Parity projection is contractive.

For the weight bound, apply the last step of Local generation to single fields. With a completed exterior the estimate for the two-label thin product used there is unchanged since the exterior groups in (5) were already allowed to have arbitrary internal coincidences. Separated null fields beside such exteriors are scalars after subtracting the other representatives, by Equation contacts (1) with no incident positions. Thus the finite-generation seminorm argument in Local generation applies also to these exteriors. Alternatively, after obtaining the arbitrary-word result use it to approximate all the exterior products at the same time as testing a fixed relation. No reduction of the approximation at a coincidence to bare fields of a universal low spin is assumed.

## 4. Consequences for physical products

First take $W=1$ in (1). This proves equality of the two state spaces. Taking scalar products with the vacuum also proves approximation in expectations beside every prescribed finite family of exterior products. For this use a translation puts all the supports in one positive half with a margin. Every flux tested on products below is defined by a plateau $f$ equal to one near the active supports and with derivative separated from them. Conservation beside a completed product follows from the separated null statement, applied to the divergences. This makes the plateau independent of its particular choice when it encloses the same insertions.

Let $\partial_\nu^{\rm tot}$ denote the plus common derivative of a joint **test**, summed over the positions. For an enclosing stress shell and an exterior product $W$ outside the support of $f$,
$$
            \omega_\infty((\mathsf p_\nu P) W)
                         =-\omega_\infty((\partial_\nu^{\rm tot}P)W).
                                                                    \tag{7}
$$
Here $\partial_\nu^{\rm tot}P$ means apply the derivative to the profile. To justify (7) for the approximation, take a word $E$ for the active product first. Approximate $W$ beside both the shell with $E$ and $\partial_\nu^{\rm tot}E$ using (1). This gives the identity with $E$ and the actual $W$ by Translations. Move the derivative onto the test of $W$ by exact physical translation invariance on completed products. Now approximate $P$ beside the shell with $W$ and the differentiated $W$. Move the derivative back by invariance. This proves (7) without taking a derivative of a varying approximant.

Under the zero-energy choice, for the total outer surface on every such $P$,
$$
     \omega_\infty(\mathsf q P)=\omega_\infty(\bar{\mathsf q} P)
       =\omega_\infty(\mathsf M_A P)=\omega_\infty(\mathsf p P)=0.     \tag{8}
$$
Use (1) inside a fixed plateau with the differentiated current as one exterior, then apply Charges (1), Rotations section 4 and (7). This does **not** say that a particular extension to a coincident diagonal has the ordinary linear rotation rule there. The integrated rotation may have extra diagonal terms. Equation (8) states the vanishing of its enclosing flux.

Finally let the support of $P$ and the plateau for $Q$ lie in positive time. In (1) take both the empty exterior and the differentiated current as exteriors. Then $[E]\to[P]$ and $Q_\alpha[E]\to[\mathsf q_\alpha P]$. The relation on smeared words follows from the point calculation in Charges by norm integration of the smooth pairings, or a graph approximation by finite point sums. Closedness now gives
$$
        Q_\alpha[P]=[\mathsf q_\alpha P],\qquad
        Q_\alpha^*[P]=-\sum_{\dot\beta}S_{\alpha\dot\beta}
                                              [\bar{\mathsf q}_{\dot\beta}P].
                                                                    \tag{9}
$$
The right sides are themselves products of the admitted kind. Time and spatial derivatives of profile translates converge in norm by the joint finite seminorm bounds, with values again on this domain. Consequently the span of these classes and the vacuum lies in all finite product domains of $H,\mathbf P,Q_\alpha,Q_\alpha^*$ and is invariant there. It is a core by heat smoothing as in Charges. This deduction does not identify an individual measured link as a local physical state. The normalization and support of an auxiliary measurement require its own reconstruction.

[Finite checks](check_simple_completion.py) exercise the coefficient partition, gain at increasing tuning order and support splitting.
