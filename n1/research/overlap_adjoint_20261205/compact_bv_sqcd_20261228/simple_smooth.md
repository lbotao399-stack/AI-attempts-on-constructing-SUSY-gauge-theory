# Smooth separated functions and the sign of the vacuum term

## 1. Scope

Under [Trace](simple_trace.md), including the estimates of [Short distances](simple_short_distance.md) and [Positive products](simple_positive.md), take a four-space limit with bounded vacuum deficit. The physical periods tend to infinity. The fitted data need only converge at each fixed level. Use the reflection convention of [Sign](../overlap_vacuum_energy_sign_dec25.md) section 4 and the same parent revision as Trace. We will obtain
$$
 \begin{gathered}
      |\partial^\alpha G(x_1,\ldots,x_n)|
          \le C_{\alpha,\epsilon,n}\,
           d_x^{-\sum_j w_j-|\alpha|-\epsilon},\qquad
           d_x=\min(1,\min_{i<j}|x_i-x_j|),                          \tag{1}\\
        \mathfrak m\le0,\qquad e=-\mathfrak m/a\ge0.                \tag{2}
 \end{gathered}
$$
Here $G$ is the smooth representative of the separated distribution of fields in $\mathfrak M$ of Trace section 3. For a derivative field increase $w_j$ by the number of derivatives. For a single point put $d_x=1$. Bounds may depend on the fixed fields, schedule and couplings. We use the same statement with a uniform bound on the deficit and on the fixed-coordinate norms of the chosen fields. These are conditional results. In particular the sign (2) is **after** passage to four-space. We do not infer it by reflection at finite cutoff.

We give a proof of (1) by taking Fourier coefficients in disjoint small balls. This avoids a change-of-ratio estimate between mollifiers. It also applies to any new fields of bounded weight for which translation flux holds, with the modification at the end of section 2.

## 2. Estimates on one length scale

Use first non-derivative representatives of weights $w_i\le4$. Write $t=a_q$ for an arbitrary sufficiently small spacing, and take smooth shapes $f_i$ supported in fixed-radius balls in their own scaled coordinates. The supports at physical scale $t$ about $z_i$ are separated by at least $\epsilon_0 t$, $\epsilon_0>0$. There is no upper bound on the distances of the centers from one another. For the list of labels of length $n$ we have
$$
 \left|\omega_A\left(\prod_i O_i(f_i((\cdot-z_i)/t))\right)\right|
          \le C_{n,\epsilon,\epsilon_0}\,
                 t^{\sum_i(4-w_i)-\epsilon}
                            \prod_i\|f_i\|_{C^6}.                    \tag{3}
$$
One may include any **fixed finite** number of extra weight-four tensor insertions, with the same number of derivatives **per** profile in (3). The constant and the onset can change. These estimates for arbitrary $q$, including at changes of order, do not require a Gaussian comparison.

Here are the details. In [Products section 1](../overlap_schedule_products_dec26.md) the derivative bound per label for the arrays is $D+1$, $D=\max(5,4+\lceil n(\Delta-4)_+\rceil)$. Hence $D=5$ throughout this list. There are no multi-label counterterms on the separated supports. Converting a fixed-coordinate label to its normalization at $q$ costs $C_\eta M_{0,q}^{w_i-4+\eta}$ by [Columns section 5](simple_columns.md). Indeed every lowering with a profile derivative through weight $w_i$ puts its stipulated power of $\rho_s$ on that derivative. At the upper endpoint the change from $\rho_q$ to $a_q$ costs a power of $b_q$. The inverse estimate also on lower weights follows by working on the list through $w_i$ for that singleton. For a vector in a mixture of weights take the largest weight indicated. The constants for centering are harmless for (3) as discussed below.

For the scaled profiles, section 2 of Short distances gives a bound $P_q^C$ on normalized words. In that proof the estimates on the scalar sums and the reflected **uncompared** arrays use $x_s=x_q+B_g\log M_{q,s}$, $b_s\le C b_q M_{q,s}^{1/20}$, the one-child linear powers through the fixed list and the charged separation cover. These hold also when the index or $h_s$ changes within $4K_q$. For $s\ge q$ a scale-$q$ test has norm bounded by $C b_q^{12}\|f_i\|_{C^6}$ because $\rho_s/a_q\le b_q^2$. Below $q$ use the total norms of the actual propagated marks with the scaled test already attached. The factor $M_{s,q}^{-29/10}$ follows from the lowest nonconstant weight three. This step needs no new profile derivatives. If centers lie in several cells, choose the cell side and the grid offset as in Positive products after (7), with a fixed margin to the faces. In each cell use the short-distance calculation with this subset of the profiles. Their mutual lower bound on separation suffices for the cover, and the total-norm estimate for a singleton only sees its own ball. Cross-cell joins have the fixed physical separation gain. The reflected copies of the subtracted words therefore have the same estimate per required cell as there, and summing the within-cell scalar partitions gives $P_q^C$ for the full word.

For a centered field the corrected singleton subtraction cancels between the field and its mean. The uncorrected array with its extraction removed has mean bounded by the singleton version of the same estimates. Thus centering simply subtracts this latter number. For the physical translation correction (8) of Positive products, a singleton with no chosen centering uses the average of the corresponding one-label evaluation over translates, so obeys the same bound. Both facts also follow by the connected-coefficient identity there. This proves (3) since $P_q^C\le C_\eta M_{0,q}^\eta$ and the loss can be shared among any finite number of labels.

In the following use of (3) for fields of higher weights, the needed number of derivatives can still be fixed independently of extra tensor insertions. To see this, replace $n(\Delta-4)_+$ by the sum $\sum_i(w_i-4)_+$ on the original list and choose $D$ at least $5$ and at least every $\lceil w_i\rceil$. Every nonempty subset still obeys $w_I\le D$ in Columns (6), including any number of new weight-four fields. The single-label arrays fit this same reading order, and the subtractions for a subset use at most $w_I$ derivatives. The connected-operation estimates on separated profiles differentiate the kernel variables and leave the scale-norm orders of the input profiles unchanged. Thus the proof of Products sections 2–4, or directly the proof above using only singletons and joins on separated supports, uses $D+1$ profile derivatives per label. The order at which the number of hits is available increases with the size of the enlarged list. It affects the scale onset and constants, with no change in $D$. One can reserve additional fixed derivatives for any derivative coordinates used as independent entries.

## 3. Fourier proof

Fix $x=(x_1,\ldots,x_n)$ separated. Choose $t=a_q\le c d_x<a_{q-1}$ with $c$ a sufficiently small fixed constant, adjusting it also for the onset of (3). Localize about $x_i$ in $y_i=(u_i-x_i)/t$ by smooth bump cutoffs $\psi_i$ equal to one in smaller balls. Use a fixed cube containing each unit ball in its interior, with normalized periodic Fourier variables. For the Fourier coefficients of the distribution in the $y_i$, including the factor $t^{-4n}$ in the transformation of a distribution represented by a function, (3) gives
$$
     C t^{-\sum_i w_i-\epsilon}\prod_i(1+|p_i|)^6
$$
on tests $e^{i p_i\cdot y_i}\psi_i(y_i)$. Allow a fixed frequency normalization in $p_i$.

Choose one component of maximum modulus over the whole frequency tuple, say $p_{i\nu}$. For any integer $K\ge0$ use the exact identity
$$
   (i p_{i\nu})^K e^{ip_i\cdot y_i}\psi_i
     =\sum_{j=0}^K(-1)^{K-j}{K\choose j}\,
        \partial_{y_{i\nu}}^{\,j}
              \big(e^{ip_i\cdot y_i}\partial_{y_{i\nu}}^{K-j}\psi_i\big).
                                                                    \tag{4}
$$
Each outer derivative can be moved by Trace section 3 using a shell with support disjoint from that ball. Indeed $O_i(\partial_\nu h)$ is $-\Theta_{\mu\nu}(\partial_\mu f) O_i(h)$ beside the others, with $f=1$ near $h$ and zero near them. Choose $K$ nested disjoint shells in a fixed scaled annulus about $x_i$, using the innermost last. The conversion of $\partial_y$ to $t\partial_u$ cancels the $t^{-1}$ from differentiating the shell. The other profiles have not changed, and the new tests are fixed shapes in scaled coordinates. The new labels have $w=4$, so the bound from (3) with any given $K$ has **the same power** of $t$ and the same frequency growth. If $|p|\ge1$, (4) therefore gives the additional decay $C_K(1+|p|)^{-K}$.

Take $K>6n+4n+|\alpha|+1$. The Fourier series and its derivatives through $\alpha$ converge absolutely, uniformly in the smaller balls after taking out the size bound. They represent the distribution there by uniqueness. Each physical derivative costs $t^{-1}$. Finally $t^{-1}\le C_\epsilon d_x^{-1-\epsilon}$ for every positive $\epsilon$ since $d_x/t\le C L_q$ and $\log L_q=o(\log M_{0,q-1})$. Choosing the losses accordingly proves (1). The choices for large $d_x$ use a fixed small spacing. Derivative fields follow by distributional differentiation away from the diagonals. For the additional fields of section 2 with the translation law one replaces $6$ by the stated fixed seminorm order. This argument uses neither continuous rotations nor positivity of a reconstructed Hamiltonian.


## 4. Reflection and the sign

Use time axis 4. With $S=C\gamma_4$ and the opposite output parities related as in Flux, put
$$
      g_\mu(x)=\sum_{\alpha\dot\alpha} S_{\alpha\dot\alpha}
           \,\omega_A\big(\bar J_{\mu\dot\alpha}(x)J_{4\alpha}(0)\big),
                   \qquad x=(s,\mathbf z)\ne0 .
$$
It is conserved off zero and odd under $x\mapsto-x$ by inversion. Its outward flux is $\Phi=-2\mathfrak m$, since $\sum S_{\alpha\dot\alpha}t^4_{\alpha\dot\alpha}=2$ and the cutoff detecting $\mathfrak m$ decreases outward. In particular our definition of the flux of a current on a field uses the negative of the outward surface integral. By (1) we have $|g_\mu|\le C_\epsilon |x|^{-7-\epsilon}$ at small distance, and bounded derivatives of every finite order for $|x|\ge1/2$.

For $\phi\in C_c^\infty(\mathbb R^3)$ real with $\int\phi^2=1$, put $\chi=\phi*\phi^\vee$, $\phi^\vee(x)=\phi(-x)$, $\chi_R(\mathbf z)=\chi(\mathbf z/R)$ and
$$
               A_R(s)=\int \chi_R(\mathbf z) g_4(s,\mathbf z)\,d^3z ,
                            \qquad s>0 .
$$
This is nonnegative and nonincreasing. Indeed smear $J_4$ on a time slice with $R^{-3/2}\phi(\cdot/R)$ and sum the reflection forms over its two output indices. An arbitrarily thin smooth time approximation converges in reflected pairings by (1). Reflection sends $J_{4\alpha}$ to $-S_{\alpha\dot\alpha}\bar J_{4\dot\alpha}$, and oddness removes the minus on exchanging the spatial variables. Thus $A_R(s+t)$ is a positive kernel for $s,t>0$. In particular
$$
                  0\le A_R((s+t)/2)^2\le A_R(s)A_R(t).
$$
Continuity and boundedness on $[s_0,\infty)$ for each $s_0>0$ imply monotonicity. Any strict increase would give at least geometric growth on continuing the same spacing, or an immediate contradiction if the lower value is zero. This proof of the monotonicity step in Sign Lemma 3 uses only separated products.

For clarity we give the balance estimate, since nonnegativity on a slice alone does not determine the flux. Put $Z=\{|s|\le1,|\mathbf z|\le1\}$ and
$$
 h_R(s)=\int\sum_{j=1}^3 \partial_j\chi_R(\mathbf z)
                                      g_j(s,\mathbf z)\,d^3z .
$$
Use real parts for the estimates on this integral over subsets. For $s>0$, $h_R=A_R'\le0$ by conservation. The full integral is even for $s\ne0$. Denote by $h_R^>$ the contribution from $|\mathbf z|>1$. Divergence on the strip $|s|\le t$, $t>1$, with $Z$ removed gives
$$
       2A_R(t)-\Phi
         =2\int_0^1 h_R^>(s)\,ds+2\int_1^t h_R(s)\,ds+O(R^{-2}).
$$
We used $\chi_R=1+O(R^{-2})$ on $Z$. For $0<s\le1$, $|\nabla\chi_R|\le C\min(R^{-1},|\mathbf z|R^{-2})$ and (1) bound the near part by $C_\epsilon R^{-2}s^{-3-\epsilon}$. Thus the real part of the far part has this upper bound too. Across $s=0$ the far integral is smooth and even, with second derivative bounded by $C R^2$ by (1). On $[0,s_1]$ compare to its value at $s_1$ and on $[s_1,1]$ use the first estimate. This gives
$$
          \operatorname{Re}\int_0^1 h_R^>(s)\,ds
             \le C_\epsilon(R^{-2}s_1^{-2-\epsilon}+R^2s_1^3).
$$
In fact the flux is real. Apply the same estimates to the absolute value of the **imaginary part** of $h_R^>$, since the full $h_R$ is real for $s>0$. This bounds $|\operatorname{Im}\Phi|$ by a quantity tending to zero. With $s_1=R^{-4/5}$ it follows that
$$
                0\le 2A_R(t)\le\Phi+C_\epsilon R^{-2/5+\epsilon}      \tag{5}
$$
for $t>1$. Letting $R$ increase proves (2). By changing the constant radius of $Z$, the same estimate holds for $t$ above any fixed positive threshold. In particular if $e=0$ the square norm of a sharp-time current smeared with $\phi(\cdot/R)$ is $O_\epsilon(R^{13/5+\epsilon})$. That estimate by itself would not prove convergence of a spatial integral of the current as an operator.

[Finite checks](check_simple_smooth.py) exercise the coordinate identities, the independence from the number of added shells in the powers, and the positivity and balance tests on a conserved kernel.
