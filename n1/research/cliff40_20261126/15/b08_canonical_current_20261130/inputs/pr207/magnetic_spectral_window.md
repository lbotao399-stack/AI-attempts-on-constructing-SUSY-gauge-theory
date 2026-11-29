# Subvolume lower bound for the separated magnetic Ward current

Fix $K_0>0$, $3\mid N$, $|m|\le1/2592$ and $\beta=4\log N/K_0$. Let $V=N^3$, $Z_N=\operatorname{Tr}_{\rm phys}T^N$ and use all four outputs of the original spatially summed magnetic mark $T_{\chi^B_\alpha}$. Its original separated selfcorrelation $c_2^B(t)$ satisfies, for all sufficiently large cutoffs,
$$
 \frac{c}{\beta}\,N^{-Ct}\le c_2^B(t)\le\frac{C'}\beta ,
 \qquad t=N/3.                                                       \tag{1}
$$
The constants are independent of the cutoff and of the mass in the entire cap. The same calculation gives the lower exponent $\min(t,N-t)$ at every separated time of the dictionary. Each history has the original signed Majorana normalization. The mixed electric and magnetic contributions to the physical Ward numerator still require their relative orientation.

## Thermal transition window

Write $M_g=(vF)^{1/2}$, where $v$ and $F=F_m^{\rm can}$ are the spatial Wilson factor and the canonical Fock density. The [ordered magnetic vertex](reviews/ordered_magnetic_norm.md) is the multiplication $O_\alpha=F^{-1/2}F[\sum_x\chi^B_\alpha(x)]F^{-1/2}$ and exactly $T_{\chi^B_\alpha}=T O_\alpha T$. For the spin-summed squared matrix elements in a complete physical transfer eigenbasis, with eigenvalues $\lambda_r>0$, the equal-time measure gives each ordered pair $(r,s)$ the weight $Z_N^{-1}\lambda_s^N\sum_{\alpha\,{\rm outputs}}|(O_\alpha)_{rs}|^2$. Propagation to time $t$ multiplies each weight by $(\lambda_r/\lambda_s)^t$. All four outputs together obey adjoint symmetry. The [equal-time CAR identity](reviews/ordered_magnetic_norm.md) places their total mass between $2/(7+m)$ and $2/(1+m)$ times the vacuum expectation of the sum of squared magnetic clovers on the spatial slice. The latter expectation lies between $cV/\beta$ and $C V/\beta$. For the upper bound use the same review, equation (6). For the lower bound repeat the [one-private-link clover estimate](physical_current_floor.md) with vacuum column $T^{N/2}$, replacing the propagated inverse moment by
$$
 e^{40V}\lambda_0^{3V} Z_{N-1}/Z_N
 \le e^{150V}\lambda_0^{-3(N+1)/(N-1)},\qquad Z_{N-1}=\operatorname{Tr}_{\rm phys}T^{N-1}.
$$
Here $\lambda_0$ denotes the one-link Wilson integral, distinguished from the transfer eigenvalues by its one-link argument. The logarithm of the right side is $O(V)$, so the exponential small-ball bound supplies a uniform strictly positive lower constant. It suffices to retain a fixed fraction of this equal-time weight in $\lambda_s/\lambda_r\le N^C$.

## A finite-link approximation in the original thermal norm

The linear CAR rows of $M_g^{-1}O_\alpha M_g$ are either the original magnetic creation row, or $F^{-1}A F$ for an annihilation row $A$ with two-spinor coefficient $h$. In the [Gaussian matrix of the canonical source](../b08_complete_current_energy_20261128/integrated/sources/source_transfer_theorem.md), the top block row of the inverse one-particle conjugation matrix is $B_m^{-1}(I,-A_{\rm can}^{\dagger})$. Here $B_m=(m+4)I-\sum_{i\,{\rm spatial}}(T_i+T_i^\dagger)/2$ has spectrum in $[1+m,7+m]$, and $\|A_{\rm can}\|\le3$. Approximate $B_m^{-1}$ by
$$
 \frac1{4+m}\sum_{k=0}^{d}\left(I-\frac{B_m}{4+m}\right)^k .
$$
The operator error is at most $(1+m)^{-1}[3/(4+m)]^{d+1}$. The degree $d$ can be fixed once for the mass cap. Each approximate row, denoted here by $E_\alpha$, is a sum of at most $C_d V$ finite link words times canonical operators. Each word has degree bounded solely in terms of $d$, counting adjoint matrices as pairs of fundamental matrices and retaining repeated links with multiplicity. Gauge covariance is preserved since the polynomial uses the original covariant hopping matrix.

Set $\widetilde O_\alpha=M_g E_\alpha M_g^{-1}$. On the linear span of canonical annihilators and creators, conjugation by $F^{1/2}$ has bounded norm uniformly in the volume. Indeed its one-particle matrix is the positive square root of the Gaussian conjugation matrix $L^\dagger\operatorname{diag}(B_m,B_m^{-T})L$, where $L$ is triangular with lower block $A_{\rm can}$. Its norm is at most $\sqrt{128}$ on the cap. A linear CAR row with coefficient vector $w$ satisfies $X^\dagger X\le\|w\|^2 I$ by the equal-time anticommutator. The squared operator error, summed over spinors, is therefore at most a constant times $[3/(4+m)]^{2d+2}\operatorname{tr}(h h^\dagger)$. The [exact ordered identity](reviews/ordered_magnetic_norm.md) gives a pointwise lower bound $\operatorname{tr}(h h^\dagger)/(7+m)$ for the sum of $O_\alpha^\dagger O_\alpha$. Choose fixed $d$ so that the thermal Hilbert–Schmidt norm of all four errors is at most $1/8$ times that of the four original vertices. This comparison is made before imposing any spectral window.

## One inverse-transfer moment of the finite words

The polar factor of $K^{1/2}M_g$ unitarily takes $T=M_g K M_g$ to the kinetic-centered transfer. Under the same polar factor the squared thermal norm of $T^{-1/2}\widetilde O_\alpha T^{1/2}$ is that of $K^{-1/2}E_\alpha K^{1/2}$ in the kinetic-centered vacuum. The inverse is taken in its closed form domain. To bound it, on a spatial link in representation label $j$ of dimension $j+1$, write $L(j)=-\log(\lambda_j^{\rm link}/\lambda_0)$, with $\lambda_j^{\rm link}=2e^{-\beta}I_{j+1}(\beta)/\beta$. The [one-link recurrence and full-representation bound](../b08_complete_current_energy_20261128/current/local_haar_current_transport.md) give
$$
 \lambda_j^{\rm link}/\lambda_{j+1}^{\rm link}\le1+2(j+2)/\beta,
 \qquad L(j)\ge j(j+1)/[2(\beta+j)].
$$
A fundamental link factor shifts $j$ by at most one. A word of total degree $D$ uses at most $D$ links and has a bounded number of shift vectors independent of $V$. For each fixed shift the source and target representation blocks at different initial label tuples are orthogonal. The ratio of the input and output kinetic square roots is bounded by $C_D(1+\sum_{e\,{\rm links}} L(j_e))^{D/2}$, using $\beta\ge1$ and $j\le\beta+4L(j)$. Each word has bounded unweighted norm. Summing the shifts, then the at most $C_dV$ words, bounds the squared thermal norm by
$$
 C_d V^2\,\mathbb E_{\rm kin,vac}
 \left(1+\sum_{e\,{\rm links}}L(j_e)\right)^D .
$$
In this representation $T\le e^{40V}K$, so the expectation of $\exp(\sum_e L(j_e))$ under $T^N/Z_N$ is at most $e^{40V}\lambda_0^{3V} Z_{N-1}/Z_N$. It has logarithm at most $C V$. The probability of exceeding $CV+y$ in the nonnegative sum is therefore at most $e^{-y}$ for $y\ge0$. Integration gives a $C_D(1+V)^D$ bound on its $D$th moment. Finite representation projections converge in this polynomially weighted norm. Closedness of $K^{-1/2}$ extends the bound to the thermal columns; no inverse convolution is applied to the original rational function of the links. It follows that
$$
 Z_N^{-1}\sum_{r,s,\alpha\,{\rm states\ and\ outputs}}
 \lambda_s^N\frac{\lambda_s}{\lambda_r}
 |(\widetilde O_\alpha)_{rs}|^2
 \le C_d (1+V)^{D+2}.
$$

For a sufficiently large fixed $C$, Markov's inequality makes the norm of the approximants on $\lambda_s/\lambda_r>N^C$ at most $1/8$ of the total norm of the original vertices, since that original squared norm is at least $cV/\beta$. The triangle inequality on the discarded spectral pairs gives at most $1/4$ of the original norm there. At least $15/16$ of the original squared norm is retained. Multiplying only the retained nonnegative weights by the true thermal propagation factor yields (1). [Independent spectral-window and domain check](reviews/magnetic_spectral_window.md)

## Explicit exponent on the full cap

The [independent calculation](reviews/magnetic_spectral_window.md) reduces the exponent in (1) to $C=10$. It retains the creation rows exactly and uses $A/17$ for the trial annihilation row before conjugation by $M_g$. For its CAR coefficient error, conjugation back gives the quadratic-form bound
$$
 B_m^{-1}-\frac2{17}I+
 \frac{B_m+A_{\rm can}^\dagger B_m^{-T}A_{\rm can}}{17^2}
 \le \left(1-\frac{1+m}{17}\right)B_m^{-1}.
$$
Indeed $7+m+9/(1+m)<17$ throughout the cap. The norm ratio is strictly less than one uniformly. Each trial row uses only the four edges of an original elementary leaf and its local canonical mode. The anticommutators of half-conjugated odd rows with disjoint supports vanish, including for the adjoint rows. Bounded overlap now gives the total inverse moment at most $C(V+\mathbb E_{\rm kin,vac}(\sum_e L(j_e))^4)\le C'V^4$. At threshold $N^{10}$ the discarded squared trial norm divided by the exact equal-time mass is at most $C\beta V^3/N^{10}=C\beta/N$. A fixed fraction of the exact transition weight is therefore retained. All original rows are restored before taking time powers.

## Constant transfer ratio in the October forest interval

On $\max(-1/2592,-3g_N^2/25)\le m\le1/2592$ the unrestricted ordinary bare vacuum obeys the [October sign bound](forest_center_window.md). The [kinetic Casimir and adjacent-slice integral](reviews/forest_magnetic_propagation.md) improve (1) to
$$
 \frac c\beta e^{-C\min(t,N-t)}\le c_2^B(t)\le\frac{C'}\beta .
$$
To see the change in the inverse moment, insert a power of the one-link Casimir in the kinetic vacuum trace and fuse the two halves of its temporal kernel. The sole change to the spacetime path integral is replacement of the corresponding Wilson temporal weight $W_\beta$ by its Casimir derivative. For the original absolute-Pfaffian probability the mean price of each plaquette is at most $C/\beta$ by the action tilt and translation within the given orientation. Its partition divided by the original signed partition is bounded by the forest theorem. In the radial coordinate $x=\operatorname{tr}U/2$, the term of degree $2k$ in $\beta$ in the $k$th Casimir derivative divided by $W_\beta$ is $(-1/4)^k\beta^{2k}(1-x^2)^k$. All lower-degree coefficients are bounded on $[-1,1]$. Hence the kinetic-vacuum expectation of $(j_e/\beta)^{2k}$ is at most $C_k/\beta$ for each fixed $k\ge1$.

For each real color component $h$ of an original leaf, the squared norm of $K^{1/2}hK^{-1/2}$ on the kinetic vacuum, summed over color, is the physical signed insertion of the two adjacent leaf vectors contracted across a temporal parallel transport. Its absolute value is at most $C/\beta$ by the same price estimate. The difference of the two half-conjugations of $h$ has squared norm at most $C/\beta$ by the adjacent Bessel-ratio bounds and the fixed-order Casimir estimates. Thus all leaf operators and their adjoints needed for the finite-overlap $1/17$ trial vertex cost at most $C/\beta$ in squared thermal norm. The total first inverse-transfer moment is at most $C_1 V/\beta$, while the original equal-time weight is at least $c_0 V/\beta$. If $q<1$ is the uniform norm ratio of the approximation error, any fixed $R>\max(1,4C_1/[c_0(1-q)^2])$ leaves a positive fraction of the exact weight in $\lambda_s/\lambda_r\le R$. This yields the displayed lower bound in the original physical normalization. [Exact Casimir and Gaussian checks](reviews/check_magnetic_windows.py)

In particular the *unrestricted magnetic selfcorrelation* has a relative local evaluation on adjoint links at $t=N/3$. Apply the [signed four-face patch bound](forest_center_window.md) to its individual magnetic leaves and their original two-row cofactor. There are polynomially many terms. With radius $r=\lceil L N/\log N\rceil$ the absolute normalized error has logarithmic upper rate at most $-16L/K_0$ in units of $N$. Dividing by the new floor makes the relative upper rate at most $-16L/K_0+C/3$. Any fixed $L>CK_0/48$ therefore gives an eventually positive local adjoint integral with exponentially vanishing relative error. With $r=\lceil N/\sqrt{\log N}\rceil$ the relative error decays faster than $e^{-dN}$ for every $d>0$. This comparison uses the magnetic mark at both ends. The full mass numerator also needs its electric and mixed marks.
