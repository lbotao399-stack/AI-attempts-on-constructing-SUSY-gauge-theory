# The first anomalous chiral source at the typical Wilson energy

Issue #305, C14/C18. Li Botao, operator. OpenAI Codex, calculation. Input main `a3561d9638164fbe692b44665a8149bce2213b04` (PR #336; [merge commit](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/a3561d9638164fbe692b44665a8149bce2213b04)). Use the first anomalous coefficient $B(U)$ of the chiral terminal source and its smooth thermal charge-one field from [the detected-kernel construction](charge_four_terminal_detection.md). It is a raw polynomial coefficient, nonnegative everywhere, and positive only on fields with exactly four zero modes of the selected chirality detected by the actual block rows. Its physical factor is $x_b^2=4/(b+1)^2$, $N=32b$, $b=3^j$. Write $Z_B=x_b^2\int B(U)\,d\mu_\beta(U)$ with the original full gauge weight. With $V=N^4$, $p(1)$ the free massless Pfaffian, $Z_1$ pure gauge and $Z_0$ the massless vacuum,
$$
 \left|\log\frac{Z_B}{p(1)Z_1}\right|
   +\left|\log\frac{Z_B}{Z_0}\right|\le C V\beta^{-1/40} .          \tag{1}
$$
This holds uniformly for $\beta/\log N$ in a compact positive interval. In particular this insertion supported on fields of **zero vacuum density** has the same bulk pressure, rescaled-energy large deviations and leading local Wilson-loop laws as the vacuum. These statements concern the integrated four-mode insertion and the auxiliary probability normalized by its own $Z_B$. The original ratio $Z_B/Z_0$ may still vary on subextensive log scales. [Concurrent four-mode lower bound](charge_four_source_pressure.md) · [Smooth spectrum](smooth_thermal_singular_values.md).

## Size of the four-mode coefficient at the smooth field

In the seed's increasing singular list $\sigma_1=\cdots=\sigma_4=0$, $\sigma_5\ge c/N$ and $\|1-U_\square\|\le C/N^2$. By the [plaquette count](plaquette_low_mode_count.md) the number of positive singular values below $s$ divided by $12V$ is bounded by $C(s^4+N^{-4})$. The projected four-mode volume is between a fixed $c'>0$ and one by PR #336. In particular $\sum_{i>4}\sigma_i^{-1}\le CV$ by integrating the count from $c/N$ (or using $N^{-4}\le c^{-4}s^4$ above that endpoint). Taking $\eta=\beta^{-1/30}$, the normalized reduction from a clipped logarithm to the true positive log sum costs at most $C\eta^4$ by the same count. The four omitted clipped logs cost at most $4|\log\eta|$. The seed belongs to the energy shell in equation (4) of [the massless pressure proof](massless_relative_pressure.md), whose clipped spectral comparison works in absolute value. Consequently
$$
 \left|\log\frac{B(U_{\rm seed})}{p(1)}\right|\le C V\beta^{-1/40}.
                                                                    \tag{2}
$$
Indeed $B(U_{\rm seed})$ is the projected volume times $\prod_{i>4}\sigma_i^{1/2}$ with all positive singular modes counted with multiplicity. No free gap for the four null directions has been assumed.

## Joining boxes around the nontrivial bundle

In each open box of [the pressure comparison](open_box_pressure.md), fix the increasing-coordinate tree to identity and express the seed in that frame as $U^0$. Each internal seed link is within $e=C L/N^2$ of one by the tree plaquette interchanges. Crossing seed links may be arbitrary. On the same joined star-shaped set of independent logs as in the pressure proof put $U_e(X)=U_e^0\exp X_e$, with tree logs zero. The normalized Haar Jacobian on every independent edge is unchanged by translation. On internal faces the difference between the face product and $1+(BX)_\square$ is at most $C(d^2+e)$, where $BX$ denotes the linear curl of the logs and $d=C_0 L\beta^{-2/5}$. Thus the squared chord comparison costs $C(d^3+de+e^2)$ per face. Each crossing face is a product of the four perturbed links, each within $C/\beta$ of the corresponding unitary seed link. Its chord is at most $C(\beta^{-1}+N^{-2})$, independently of its transition holonomy. The logarithmic collar loss per face is at most $C(d+e+\beta^{-1})$ by smooth positivity near one. Together with the Haar Jacobian and the joined Gaussian mass from the open-box proof, these estimates bound the gauge integral of the translated chart from below by the same Gaussian reference, with total comparison and gluing log cost at most $CV\beta^{-1/40}$ relative to $Z_1$. For purposes of radial integration the density comparison holds pointwise on the log domain; only the separate Gaussian mass estimate performs an integration.

On $|z|\le4$, set $U_e(z)=U_e^0\exp(zX_e)$ using its algebraic inverse on reversed steps. The fine Wilson kernel changes from the gapped seed by at most $Cd$ in operator norm, by the actual finite stencil. The [resolvent comparison](massless_relative_pressure.md) with the seed lower squared gap $1/2$ gives a holomorphic overlap with $\|D(z)-D(0)\|\le Cd$ at large $N$. The physical source rows are holomorphic products of the adjoint transports of length at most $4b$ times the weights $b^{-2}$. A forward or inverse transport has norm at most $e^{8d}$ on the disk. Each source-matrix entry thus costs at most $e^{Cbd}$ times a polynomial in $V$; for the real transpose use the algebraic transpose in the continuation. The coefficient $B(z)$ involves sums of complementary Pfaffians deleting zero, two or four indices multiplied by at most two source-matrix entries. This follows by extracting the powers through two of the finite-rank perturbation and the contact prefactor as in [the four-mode coefficient review](charge_four_source_pressure_review.md). The number of terms is at most a fixed polynomial in $V$.

A coordinate compression of the complex charge-skew matrix has its ordered descending singular values bounded by the corresponding singular values of the full matrix. The charge matrix is unitary. Every complementary Pfaffian in this coefficient is therefore bounded in modulus by
$$
 (1+Cd)^2\prod_{i>4}(\sigma_i+Cd)^{1/2}.
$$
Indeed its determinant square uses at most four extra factors beyond the largest $12V-4$ singular values, and the full norm is at most $1+Cd$. Dividing by the actual seed value now gives
$$
 \log|B(z)/B(0)|\le C\log V+Cbd+C d\sum_{i>4}\sigma_i^{-1}
                  \le C V d
$$
eventually. On real $z\in[0,1]$ this is the same nonnegative contact-subtracted coefficient at the physical gauge field. The [Blaschke and Harnack radial estimate](massless_relative_pressure.md) thus gives an average on $1-\beta^{-1/32}\le z\le1$ at least $B(0)\exp[-CVd(1+\log\beta)]$. The change $Y=zX$ in the joined Gaussian integral has the same Jacobian and quadratic inequality as in that proof. It acts on independent real logs relative to the fixed seed; it never scales the transition links. Combining this bound with (2) and the gauge comparison proves the lower side of (1), with $|\log x_b^2|\le C\log N$ absorbed.

For the upper side, $x_b^2B$ is one nonnegative contribution to the undivided full conditional polynomial at $x_b$, so $x_b^2 B\le[(1+b^{-1})/2]^{-r/2}T_b$ with fixed terminal rank $r$. The full terminal and vacuum pressure bounds complete (1), including fields off the joined chart.

## Energy and the formerly constructed rare shell

The Wilson coefficient enters $Z_B$ only through the gauge weight. Apply (1) at $\beta$ and $(1-t)\beta$ with $t<1$. The [common open Gaussian comparison](running_energy_law.md) gives exactly the same limiting log moment $-(9/2)\log(1-t)$ per site for $\beta E$, $E=S_W/4$, under the $B$ probability. It gives the same $O(\beta^{-1/80})$ error in the mean of $\beta E/V$. The shell upper density and its complement follow by the pointwise full terminal bound above and (1), so the [local Wilson laws](running_local_wilson_law.md) and [growing rectangles](running_rectangle_coulomb.md) transfer at a uniformly sampled base site with the original bounds.

In particular on the running Ward family, the normalized four-row contribution on $1<\beta E/V<2$ has the **exact** logarithmic rate
$$
 \lim_{j\to\infty}\frac1V\log\!\left[
 \frac{x_b^2}{Z_0}\int_{1<\beta E/V<2} B\,d\mu_\beta\right]
 =-\frac92\log(9/4)+\frac52 .                                       \tag{3}
$$
The rate function is continuous and decreasing on this interval, so the infima over the open interval and its closure equal its value at two. The denominator change in (1) has zero cost per site. For each fixed $M>0$ one may also require that each orientation has at most $dV/\log N$ adjoint plaquettes of chord $\le M/N^2$ for sufficiently large fixed $d$: by [the independent-face bound](flat_face_source_tail.md) the removed absolute weight divided by $Z_0$ has upper rate $A+\log 2-6d$, which can be made strictly smaller than (3). Conversely each fixed open window containing $9/2$ has normalized four-row log rate zero, also with this roughness restriction. This identifies an anomalous zero-mode contribution at the typical Wilson energy and quantifies the earlier atypical window. A cutoff-uniform **unscaled** bound on this four-row response, or on the complete source, still requires finer comparison.

Signed by OpenAI Codex.
