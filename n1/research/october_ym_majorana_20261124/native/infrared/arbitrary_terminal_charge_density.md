# Original high-charge source density at every prescribed native terminal field

Use the two fundamental-admissible native actions on the periodic $N^4$ lattice, $V=N^4$, $g^2=K/\log N$, $K>0$. Let $b=3^j$ divide $N$, $V_c=V/b^4$, and prescribe **arbitrary** ordered terminal links $U_c$. At fixed original source rows let the sector density be the fiber integral of $e^{-S_g/g^2}\|P_U\|_t$ divided by the single original unconditioned massless partition $Z_0(g)$. Thus the terminal variable carries its ordinary product probability Haar density. For any $|q_N|/(Vg^2)\to\infty$ with limiting upper density strictly below the [stacked-sector range](stacked_flux_physical_rate_review.md), take $b$ divisible by the fixed admissible $B_0$ there and assume
$$
 \frac{V}{b^5|q_N|}\longrightarrow0,\qquad
 \frac{V_c g^2\log(1/g)}{|q_N|}\longrightarrow0 .
 \tag{1}
$$
Then with the complete physical cell probe $F=B,t=2$, for **each exact integer charge**, uniformly over $U_c$,
$$
 \frac{g^2}{|q_N|}\log\!
 \frac{\displaystyle\int_{\pi_b U=U_c,\;q(U)=q_N}
                  e^{-S_g/g^2}\|P_U\|_2\,dH_{U_c}(U)}
      {Z_0(g)}
 \longrightarrow -8\pi^2 .                                            \tag{2}
$$
In particular all these conclusions hold in the whole stated charge range if $b^5g^2$ is bounded below by a positive constant. The upper bound, with $|q|\ge |q_N|$, holds for all the original row families of rank at most $CV$ and bounded operator norm of the [source tail theorem](hidden_flux_physical_log_rate.md), using only the second condition of (1).

**Upper bound with the common vacuum.** For $0<\lambda<1$ split the action as in that tail theorem, using the lower bound $8\pi^2|q|$. The numerator is at most
$$
 e^{-(1-\lambda)8\pi^2|q_N|/g^2+CV}
       (g/\sqrt\lambda)^{9(V-V_c)-12}.
$$
This uses the pure conditional bound at all prescribed terminal links and the pointwise bordered Pfaffian estimate. The [full massless denominator](../../../../sector_normalization.md) is at least $(cg)^{9V+3}(g/N)^{60}$ for either native action by the common two-sided fine plaquette comparison. The difference of the two Haar exponents is $-9V_c-15$. After multiplying the logarithm by $g^2/|q_N|$, (1) and $Vg^2/|q_N|\to0$ remove this power and the $O_\lambda(V+\log N)$ loss. Send $\lambda\downarrow0$ after the lattice limit.

**Changing the terminal field at controlled fine action.** Start at the strictly admissible center of the integer-sector construction at terminal identity, where
$$
 S_g\le 8\pi^2|q_N|+C N^3 .
$$
All its fine faces have a fixed admissibility margin. On an oriented terminal segment let $P_l$ be its fine path product from its starting vertex through link $l$, with $P_0=P_b=I$. For its prescribed terminal value choose a shortest logarithm $X$ with $e^X=(U_c)_e$, $\|X\|\le\pi$ in the unit quaternion angle. Set $P_l'=e^{lX/b}P_l$ for each integer prefix length $l$. The new $l$th fine bond is
$$
 (P_{l-1}')^{-1}P_l'=P_{l-1}^{-1}e^{X/b}P_{l-1}\,(P_{l-1}^{-1}P_l).
$$
Terminal segments share no positive fine bond. Modify exactly these $4bV_c$ bonds, keeping all other links. Multiplying $X$ by $t\in[0,1]$ gives a componentwise geodesic from the original field to the new center and changes any fine face by at most $4\pi/b$ in chord. For (1) in the stated bounded density range, $b\to\infty$, so its entire path stays inside the original hard faces and the exact charge is unchanged. Its squared speed in product geodesic norm is bounded by $4\pi^2 V/b^5$. Choosing any branch at a negative identity endpoint suffices for this uniform estimate.

On the strictly smaller admissible set the native gauge gradient is bounded on each link, and the geodesic gauge Hessian has spatially summable absolute rows by the [local gauge variation estimates](../extraction/sparse_native_holonomy_comparison.md). Thus its operator norm in the product Euclidean norm is bounded independently of $V$. At the starting center the squared norm of the complete gradient is at most $C N^3$. Indeed follow the product geodesic with initial velocity the negative gradient for a fixed small time $t_0>0$. The componentwise gradient bound and the uniform initial margin keep the whole path admissible. Taylor's inequality bounds the endpoint action above by $S_g-(t_0-Ct_0^2)\|\nabla S_g\|^2$. On this path the charge is unchanged and the lower bound $S_g\ge8\pi^2|q_N|$ holds. Choosing $t_0$ small proves the assertion. A second Taylor estimate along the prescribed-prefix change bounds its action increase by
$$
 C\sqrt{N^3 V/b^5}+CV/b^5.
$$
Both terms are $o(|q_N|)$ under (1), since $N^3=o(Vg^2)$.

**Lower bound.** At this new center fix the rooted within-block forest by gauge transformations which are identity at the coarse roots. The terminal products remain $U_c$ and the same fine margin holds. There are precisely $3(V-V_c)$ free group coordinates. In these coordinates perturb each free link by an independent small, symmetric Lie-algebra Haar ball of width $g$, keeping the forest and last skeleton bond fixed. All such points keep the original charge for large $N$. In product-geodesic Taylor expansion the expected linear term vanishes, and the integrated quadratic error is at most $CVg^2$ by the same Hessian bound. Jensen's inequality and the positive cell-probe identity $\|P_U\|_2=\mathcal W(L)\ge e^{-CV}$ give a fiber numerator at least
$$
 (cg)^{9(V-V_c)}\exp[-(8\pi^2|q_N|+CN^3+
             C\sqrt{N^3 V/b^5}+CV/b^5)/g^2-CV].
$$
The unconditioned vacuum is at most $(Cg)^{9V-9}$. Its subtraction and (1) prove the lower limit in (2). This also proves (2) after integrating over any terminal Haar sets if the result is divided by their own nonzero Haar volume, including sets depending on $N$. The fiberwise vacuum $Z_0(g;U_c)$ is a different normalization whose uniform lower estimate at arbitrary terminal fields would be needed to divide by it.

**Conditional vacuum on typical terminal histories.** Put $p_b(U_c)=Z_0(g;U_c)/Z_0(g)$, its actual probability density relative to product Haar. The upper pure conditional estimate at $s=g$, the pointwise vacuum bound and the unconditioned lower bound used above give
$$
 \log p_b(U_c)\le C V+(9V_c+15)\log(1/g)+60\log(N/g).
$$
The value $-\infty$ is allowed at a zero. Under the actual fine massless law,
$$
 \Pr\{p_b(\pi_bU)<e^{-V}\}
 =\int_{p_b<e^{-V}}p_b\,dH\le e^{-V}.
$$
There are at most $1+\log_3 N$ compatible depths. With probability at least $1-(1+\log_3N)e^{-V}$ all their visited terminal vacuum densities simultaneously obey the lower bound. On that same event (1) gives $g^2|\log p_b|/|q_N|\to0$ along any allowed depths and charges. Dividing (2) by $p_b$ therefore gives the **identical rate for the actually visited conditional physical vacuum at every such depth**, with the exact original source. This gives a pointwise result outside an explicitly small set in the physical terminal marginal.

For the two-sided exact sector result the second condition of (1) follows from the first. Indeed writing $R=|q_N|/(Vg^2)$ and $T=b^5|q_N|/V$, one has $b^4R=T^{4/5}R^{1/5}g^{-8/5}$; hence $\log(1/g)/(b^4R)\to0$. The separate upper bound only needs this latter condition.

**Normalization at every sufficiently deep terminal.** At $b\ge A N^{1/5}$ the [true conditional vacuum lower bound](arbitrary_terminal_massless_vacuum.md) and its [compensated-shift review](arbitrary_terminal_massless_vacuum_review.md) give $Z_0(g;U_c)\ge(cg)^{9(V-V_c)}N^{-60}$ on this trajectory. Its upper bound is $e^{CV}g^{9(V-V_c)-12}$ by the original conditional Haar estimate. Consequently $g^2|\log p_b(U_c)|/|q_N|\to0$ uniformly in every terminal array in (2), using $Vg^2/|q_N|\to0$ and $V_cg^2|\log g|/|q_N|\to0$. The limit is therefore $-8\pi^2$ also after division by the actual massless vacuum on that very fiber. For raw terminal faces of uniformly bounded physical curvature, the [fixed-depth proof](smooth_terminal_massless_vacuum.md) instead compares the numerator and denominator on the same fiber, so that their common extensive Haar powers cancel already at fixed sufficiently large $b$.
