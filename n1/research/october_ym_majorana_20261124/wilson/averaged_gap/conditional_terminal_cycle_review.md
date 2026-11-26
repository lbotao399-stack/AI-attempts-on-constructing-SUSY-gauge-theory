# Independent AI review of terminal forest and cycle conditioning

OpenAI Codex, Wilson review agent. Use the last [October gauge step][step] with fixed stiffness $z=\beta_{\rm out}\,\mathrm{penalty}\ge0$. Its link noise has central density $K_z(g)=Z^{-1}\exp[-z(1-\operatorname{Re}\operatorname{tr}_{\mathbf 2}(g)/2)]$ against probability Haar. The fermion average in this same step uses its input gauge field. Thus the final contact, zero-terminal-field fine precision, adaptive vacuum Pfaffian and fine defect flags are all determined before sampling the outgoing links. The terminal gauge variables remain the outputs of the actual tag mixture.

### Raw terminal edges

Give the incoming history a nonnegative integrable mark $M$ with total mass $A_M$. Suppose the weighted law is invariant under the nested site gauge rotations. The [calendar gauge identity][gauge] for the tag-summed transitions then makes its outgoing marginal invariant under independent rotations at the terminal sites: extend any terminal rotation to the finer sites along the embedded centers. For a set of observed bonds $E$ take a spanning forest $T$ and let $r=|E|-|T|$. The pushforward to $T$ equals $A_M$ times product Haar. Indeed site rotations act transitively on all assignments on a forest by solving for one endpoint rotation along each edge away from a root. Product Haar is the unique invariant probability.

Conditional on the full incoming history and the final site and predictor tags, the edge outputs are independent left noises times their fixed predictions. Integrate all unobserved bonds first, then bound just the $r$ factors on $E\setminus T$ by $m_z=e^{-2z}/Z$ and $M_z=1/Z$. All remaining integrals are precisely the previously identified forest marginal. The full marked density $f_M$ against product Haar therefore satisfies at every observed assignment $v$
$$
m_z^r A_M\le f_M(v)\le M_z^r A_M.
$$
Continuity of this density follows from the bounded continuous last-noise product and integrability of the mark. Hence the pointwise representative includes prescriptions of Haar-null single configurations. At $r=0$ the marked density is constant. Equivalently the expectation of every gauge-invariant incoming observable under a positive gauge-invariant reference law is unchanged by prescribing any terminal forest. The Haar assertion is made after integrating incoming fields and final tags. Gauge invariance of the tag-summed transition alone does not extend it to arbitrary marks on individual final tags.

The auxiliary vacuum mark in the [funded signed estimate][aux], with its contact determinant, has positive total $A$. The nonnegative marked majorant for undoing the auxiliary masses has total at most $\varepsilon A$, $\varepsilon\le Ce^{-c\beta^2}$, and dominates the absolute difference of the vacuum weights pointwise. Both marks are invariant. With extra fine source rows the positive auxiliary Gram estimate bounds the absolute source integrand by the product of its row weights times the sum of these two marks. The same two bounds therefore hold after fixing $v$ with relative error $\varepsilon_E=e^{2zr}\varepsilon$. If $\varepsilon_E<1$, the signed conditional density is positive, the negative probability under the absolute conditional vacuum is bounded by $\varepsilon_E/(1-\varepsilon_E)$, and the signed-normalized absolute source bound is its row-weight product times $(1+\varepsilon_E)/(1-\varepsilon_E)$. In particular $2zr=o(\beta^2)$ preserves an exponentially small error. The full comass of free or fixed-support source slots is invariant under unitary site rotations. Prescribed components or rows with final-output dependence can use this uniform majorant pointwise; their individual conditional densities need not be invariant or constant.

### Ordered loop holonomies

Take loops having disjoint underlying unoriented edges, with each edge traversed only once within its own loop. Shared vertices are allowed. Conditional on the incoming history and final tags, write $V_e=W_e Q_e$ where $W_e$ are independent noises and $Q_e$ the fixed predictions. Moving each $W_e$ to the left of the word conjugates it only by fixed predicted factors. Reversal uses $W_e^{-1}$, of the same law. Thus a loop of length $l$ has density $K_z^{*l}(hQ_{\rm loop}^{-1})$ for its ordered holonomy $h$. Distinct loops have product conditional density even when their predictions are correlated before the tags are fixed. For these holonomy bounds an arbitrary nonnegative pre-noise mark is admissible, whether gauge invariant or dependent on final tags. A mark involving the final noises needs a uniform pre-noise upper bound or a separate estimate.

For the $d$-dimensional irreducible representation of $SU(2)$, $d=1,2,\ldots$, the character at class angle $\theta$ is $\sin(d\theta)/\sin\theta$. Haar gives $2\sin^2\theta\,d\theta/\pi$. The identity $I_{d-1}(z)-I_{d+1}(z)=2dI_d(z)/z$ for the modified Bessel function gives normalized scalar multiplier $I_d(z)/I_1(z)$, including the trivial coefficient one. For $z>0$ the ratio $I_{n+1}(z)/I_n(z)$ is the mean of $t$ under the probability proportional to $e^{zt}(1-t^2)^{n-1/2}dt$ on $[-1,1]$. This follows by logarithmically differentiating the integral representation of $z^{-n}I_n(z)$. Integrating the derivative of $e^{zt}(1-t^2)^{n+1/2}$ gives
$$
z(1-\mathbb E t^2)=(2n+1)\mathbb E t,\qquad
\frac{I_{n+1}(z)}{I_n(z)}
\le \exp[-\operatorname{arsinh}((2n+1)/(2z))].
$$
Taking products from $n=1$ to $d-1$, raising to $l$, and using the character bound $d$ yields absolute uniform convergence and
$$
\|K_z^{*l}-1\|_\infty\le
\sum_{d\ge2}d^2t_l^{d-1}
=\frac{1+t_l}{(1-t_l)^3}-1=:D_l,\qquad
t_l=e^{-l\operatorname{arsinh}(3/(2z))}.
$$
For $z=0$ every nonempty loop has exactly Haar noise. Convolution with a probability density preserves the original lower and upper bounds, giving the useful strictly positive lower envelope $a_l=\max(m_z,1-D_l)$ and upper envelope $b_l=\min(M_z,1+D_l)$. For several edge-disjoint loops the signed argument above uses $\varepsilon_{\rm loops}=\varepsilon\prod_l(b_l/a_l)$, with one factor per observed loop. The individual uniform-to-Haar estimates imply joint convergence for a growing family if $\sum_l D_l\to0$. Overlapping loops do not generally have product conditional laws. A version with shared edges holds when each loop has distinct private edges that occur only once: condition also on all shared noises and use only the number of private edges for the convolution length. Two copies of a single loop have joint support on the diagonal and cannot satisfy a product-Haar envelope.

### Raw paths with degree-two interiors

For a gauge-invariant marked raw graph one can also apply these bounds before discarding the individually measured links. Partition its edges into paths having disjoint interiors of degree two, retaining one vertex as an anchor on a component consisting solely of a cycle. Gauge transformations at the suppressed interior vertices act transitively on all path-edge assignments with a fixed ordered product. Consequently the original invariant density depends only on the path products; integration over the eliminated coordinates against product Haar has unit mass. The conditional noises on separate paths yield independent translated densities $K_z^{*l}$. On the reduced graph take any spanning forest. Its marginal is still $A_M$ times product Haar by endpoint gauge invariance. Bound only the remaining paths as above. The full raw density consequently lies between $A_M\prod a_l$ and $A_M\prod b_l$, with products over reduced edges outside this forest. In particular conditioning on every raw edge of a single length-$l$ cycle, with arbitrary attached trees, costs at most $b_l/a_l$ in the conditional relative error.

[step]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Block.lean#L36-L73
[gauge]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/History.lean#L120-L134
[aux]: funded_forest_mass_window.md
