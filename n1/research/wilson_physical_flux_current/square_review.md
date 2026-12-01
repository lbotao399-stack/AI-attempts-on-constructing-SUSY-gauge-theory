# Unbounded energies created on one spatial square

**Independent review by OpenAI Codex.** On the signed-mass physical Wilson torus let $B=vF_{\rm can}$ be the positive spatial multiplication, $K$ the kinetic convolution, $G=B^{1/2}K^{1/2}$ and $\tau=\|G^\dagger G\|_{\rm phys}$. The slice-centered normalized transfer is $V=GG^\dagger/\tau$. Fix one elementary spatial square with class angle $\theta$ and let $f_l=\cos(l\theta)$ for integer $l\ge2$. For every $0<\eta<1$, uniformly in spatial volume, $\beta\ge4$ and allowed signed mass,
$$
 \frac{\|G^\dagger f_l G\|_{\rm phys}}{\tau}
 \le e^{-(1-\eta)l\log(l/\beta)}
 \qquad(l\ge A_\eta\beta).
$$

## Exact spin bandwidth on the selected gauge bond

Choose one square edge $e$, with doubled-spin projector $P_i$ on label $i$. Detach its spatial fermion hops and all four incident spatial Wilson plaquettes, keeping its full temporal kinetic convolution. Let $F_0,v_0,B_0=v_0F_0$ be the resulting multiplications and $G_0=B_0^{1/2}K^{1/2}$. Since $B_0$ is independent of the variable $U_e$, $G_0$ commutes with all the $P_i$. The detachment form bound gives $G_0^\dagger G_0\le e^{C\beta}G^\dagger G$ on the physical space.

Equation (4) of [the pinned source theorem](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dca73e7869c364b5a1a712f1da1ce65a6974ef6a/n1/research/stage25_20261124/source_transfer_theorem.md) is the full finite Berezin matrix before any spatial Wilson inverse. Its exponent splits into a part independent of $U_e$ and even bilinears for hops along $e$ in either direction. Each such term is linear in an adjoint matrix entry of $U_e$ or $U_e^{-1}$ and consumes one of the twelve independent coherent Grassmann variables at each endpoint. The coherent outer product has no link dependence. The exponential of the hopping terms therefore stops at order twelve. The adjoint representation has doubled label two, so
$$
 F_0^{-1/2}F_{\rm can}F_0^{-1/2}
 \quad\hbox{has doubled Peter–Weyl labels at most }24\hbox{ in }U_e.
$$
Both outside factors are independent of $U_e$ and its norm is at most $e^C$ uniformly in the spatial volume by the relative Fock bond comparison. Gauge-independent canonical normalizations do not change either statement.

Write $x_p=\operatorname{tr}_{\bf2}(U_p)/2$ for each of the four incident plaquettes. They are real functions of sup norm one and each contains the selected bond exactly once. The scalar magnetic factor equals
$$
 \frac{v}{v_0}
   =e^{-4\beta}\sum_{k=0}^\infty
     \frac{\beta^k}{k!}\left(\sum_{p\ni e}x_p\right)^k .
$$
Its $k$th term has sup norm at most $e^{-4\beta}(4\beta)^k/k!$ and doubled labels at most $k$ on $e$. Let $R_k$ be this term times $F_0^{-1/2}F_{\rm can}F_0^{-1/2}$. Then $\sum_kR_k=B_0^{-1/2}B B_0^{-1/2}$ in operator norm. The scalar $f_l$ commutes with all spatial multiplications, so
$$
 G^\dagger f_l G=\sum_{k\ge0} G_0^\dagger f_l R_k G_0 .
$$
On the chosen bond $f_l=(\chi_{l/2}(U_\square)-\chi_{(l-2)/2}(U_\square))/2$. Holding the other links fixed only left/right translates or inverts the argument, preserving its two representation labels. In a block from $P_j$ to $P_i$, a matrix element of $f_l R_k$ integrates a product of representation coefficients with doubled labels $j,i$, at most $k+24$, and either $l$ or $l-2$. The singlet rule therefore forces $i+j+k+26\ge l$.

## Joint label sum

Set $h_i=\|P_iG^\dagger G P_i\|_{\rm phys}/\tau$. The [sharp repeated electric bound](sharp_review.md) at operator norm gives $\sqrt{h_i}\le\exp[-(2-\epsilon)i\log(i/\beta)]$ above $A_\epsilon\beta$. Fix $0<\epsilon<1$. Below that threshold use $h_i\le1$. Since $i!\le i^i$, these two estimates give for all $i\ge0$
$$
 \sqrt{h_i}\le\frac{(C\beta)^i}{i!},\qquad
 \frac{\|G_0P_i\|_{\rm phys}}{\sqrt\tau}
 \le e^{C\beta}\sqrt{h_i}.
$$
For $t\ge1$ multiply the jointly allowed summand by $t^{i+j+k+26-l}\ge1$. Orthogonal projector insertion on both sides is justified first for finite sums and then by absolute norm convergence using the factorial bounds. Thus
$$
 \frac{\|G^\dagger f_lG\|_{\rm phys}}\tau
 \le e^{C\beta}t^{26-l}
 \sum_{i,j,k\ge0}
 \frac{(C\beta t)^i}{i!}\frac{(C\beta t)^j}{j!}
 \frac{(4\beta t)^k}{k!}
 \le e^{C'\beta t}t^{26-l}.
$$
For $l>26+C'\beta$ choose $t=(l-26)/(C'\beta)$. The bound becomes $\exp[-(l-26)\log((l-26)/(e C'\beta))]$. Its negative logarithm divided by $l\log(l/\beta)$ tends to one uniformly as $l/\beta\to\infty$. This proves the asserted upper estimate.

## Spectral measure of the local excitation

Every unit slice-centered ground vector has the form $\Omega'=G\Omega/\sqrt\tau$ for a unit kinetic-centered ground vector $\Omega$, by polar decomposition. Consequently
$$
 \|V^{1/2} f_l\Omega'\|
 =\frac{\|G^\dagger f_l G\Omega\|}{\tau},\qquad
 |\langle f_l\rangle_{\Omega'}|\le\|V^{1/2}f_l\Omega'\|,
 \qquad
 \|f_l\Omega'\|^2=\frac{1+\langle f_{2l}\rangle_{\Omega'}}2 .
$$
This gives $\|f_l\Omega'\|^2\to1/2$ uniformly. The same identities hold in the equal-weight ground purification. Their expectations pass to every common spatial subsequence of the [fixed-spacing ground-state reconstruction](time_review.md), since the squared one-step amplitude and squared norm are bounded time-one and time-zero polynomial correlations. The reconstructed local operator $f_l$ acts on the same square for every $l$.

Let $a_t$ be the fixed temporal spacing, $H=-a_t^{-1}\log V_\infty$ the reconstructed nonnegative Hamiltonian and $\psi_l=f_l\Omega/\|f_l\Omega\|$ for the limiting ground vector $\Omega$. For $l$ sufficiently large, $\|f_l\Omega\|^2\ge1/4$; using $e^{-a_t H}=V_\infty$, one has for $E\ge0$
$$
 \|\mathbf1_{[0,E]}(H)\psi_l\|^2
 \le4\exp[a_t E-2(1-\eta)l\log(l/\beta)] .
$$
In particular for $0<\varepsilon<2$, taking $a_t E=(2-\varepsilon)l\log(l/\beta)$ and $\eta=\varepsilon/4$ gives an upper bound $4e^{-(\varepsilon/2)l\log(l/\beta)}$. At every fixed coupling these unit vectors escape every finite-energy spectral subspace. They converge weakly to zero because finite-energy vectors are dense. Hence $H$ is unbounded on each such spatial limit and the real-time ground correlation of $f_l$ is nonconstant for sufficiently large $l$: a constant would have spectral measure supported at zero energy, in conflict with the displayed bound. The estimate locates a high-energy sector at fixed spacing; it gives no finite-energy continuum particle, mass gap or supersymmetry charge.

## Upper energy scale for the same vectors

There is also an upper tail for the energy distribution of these particular locally created states. Since $f_l$ is scalar it commutes with $B$. Using the physical polar unitary of $G$ and $G^\dagger G\Omega=\tau\Omega$ gives
$$
 \|V^{-1/2} f_l\Omega'\|
 =\|K^{-1/2} f_l K^{1/2}\Omega\|.
$$
To justify the domain and estimate simultaneously, split the input by the maximum doubled label $j$ of the four square bonds. On each of those bonds the multiplier $f_l$ changes the label by at most $l$, and leaves all other bond labels alone. Group blocks of $f_l$ by their four shifts as in [the kinetic half-conjugation proof](time_review.md). Each unweighted fixed-shift band has norm at most one by orthogonality, and there are at most $(2l+1)^4$ bands. The adjacent Bessel ratio bound gives on that shell
$$
 \|K^{-1/2}f_l K^{1/2}P_{\max=j}\|
 \le (2l+1)^4[1+2(j+l+1)/\beta]^{2l}.
$$
The exponent is half of four bonds times at most $l$ adjacent ratios each. Put $W=G^\dagger G/\tau$; the kinetic ground vector satisfies $W^{1/2}\Omega=\Omega$. Since the shell is dominated by the union of the four individual label-$j$ events, $\|P_{\max=j}\Omega\|\le2\sqrt{h_j}\le2(C\beta)^j/j!$. Also
$$
 [1+2(j+l+1)/\beta]^{2l}
 \le [1+2(l+1)/\beta]^{2l}e^{2j}.
$$
Thus the shell sum converges absolutely in norm. Closedness of $K^{-1/2}$ identifies the sum with the stated inverse half-step, giving
$$
 \|V^{-1/2} f_l\Omega'\|
 \le 2(2l+1)^4[1+2(l+1)/\beta]^{2l}e^{C\beta}.
$$
For each fixed $l$ the ground spectral measures of $f_l$ converge weakly in the transfer variable on the common subsequence. Test against $\min(R,x^{-1})$ and then take $R\to\infty$. The same squared bound holds on $\langle f_l\Omega,e^{a_t H}f_l\Omega\rangle$ as a quadratic form. Its logarithm divided by $l\log(l/\beta)$ has upper limit at most four, uniformly in the displayed regime; division by the squared norm of $f_l\Omega$ costs at most four. Exponential Markov for this moment and the preceding low-energy bound consequently give, for every $0<\varepsilon<2$, if $l\ge A_\varepsilon\beta$,
$$
 \Big\|\mathbf1_{\{a_tH\,\notin\,[(2-\varepsilon)l\log(l/\beta),
                         (4+\varepsilon)l\log(l/\beta)]\}}\psi_l\Big\|^2
 \le C_\varepsilon e^{-c_\varepsilon l\log(l/\beta)} .
$$
The window describes the energy distribution of the normalized one-square vectors and does not identify an energy eigenvalue.

## Sharp energy coefficient four

The preceding lower endpoint two can be improved to four by testing against the entire low-energy spectral subspace before applying the magnetic bandwidth selection. Let $\Phi=B_0^{1/2}B^{-1/2}$, $R=B_0^{-1/2}B B_0^{-1/2}$, and $U$ be the unitary in the physical polar decomposition $G/\sqrt\tau=V^{1/2}U$. Then $\|\Phi\|\le e^{C\beta}$ by the detachment comparison, $\|R\|\le e^{C\beta}$, and $\Phi^\dagger Rf_l\Phi=f_l$. For any unit vector $v$ of finite-volume energy $\le E$, set $z=U^\dagger V^{-1/2}v$. Then
$$
 \Phi v=G_0z/\sqrt\tau,\qquad \|z\|\le e^{a_tE/2},
 \qquad \Phi\Omega'=G_0\Omega/\sqrt\tau .
$$
For $r\ge A_\gamma\beta$ the [sharp one-bond repeated bound](sharp_review.md) and the detachment comparison imply
$$
 \|G_0 P_{\ge r}\|/\sqrt\tau\le
 e^{C\beta}\sum_{i\ge r}\sqrt{h_i}
 \le \exp[C\beta-(2-\gamma)r\log(r/\beta)]
$$
for each $\gamma>0$, increasing $A_\gamma$ as necessary. Here $P_{\ge r}=\sum_{i\ge r}P_i$ projects one chosen bond. For the sum bound reserve an arbitrarily small fraction of each leading exponent to sum the geometric tail. $G_0$ commutes with these angular projections.

Write $s_l=l\log(l/\beta)$ and fix $0<\varepsilon<1$. Choose $\delta,\gamma>0$ with $(2-\gamma)(1-\delta)>2-\varepsilon/4$. For example $\delta=\varepsilon/32$, $\gamma=\varepsilon/16$ work. Set $a_t E=(4-\varepsilon)s_l$. In
$$
 \langle v,f_l\Omega'\rangle=\langle\Phi v,R f_l\Phi\Omega'\rangle
$$
the contribution from $i\ge (1-\delta)l$ on the first vector is bounded by
$$
 \exp[C\beta+(2-\varepsilon/2)s_l
            -(2-\gamma)(1-\delta)l\log((1-\delta)l/\beta)]
 \le e^{-c_\varepsilon s_l}
$$
for $l\ge A_\varepsilon\beta$. The term $\log(1-\delta)$ and $C\beta$ are absorbed by increasing $A_\varepsilon$.

On $i<(1-\delta)l$ use $\|\Phi v\|\le e^{C\beta}$, independent of $E$. Keep from the other side only $j\le\delta l/3$ and from $R$ only $k\le\delta l/3$. Since $i+j+k+26<l$ for $l>78/\delta$, this entire retained block vanishes. The omitted $j$ tail of $\Phi\Omega'$ costs at most $\exp[C\beta-(2-\gamma)(\delta l/3)\log((\delta l/3)/\beta)]$ up to the integer cutoff. The omitted magnetic Taylor tail costs at most $e^C$ times the upper tail of a Poisson variable of mean $4\beta$ beyond $\delta l/3$, hence at most $e^{-c_\varepsilon s_l}$ for $l\ge A_\varepsilon\beta$. The remaining factors cost only $e^{C\beta}$. This avoids multiplying either low-branch remainder by $e^{a_t E/2}$.

Taking the supremum over unit $v$ in the low-energy subspace bounds the spectral projection norm, uniformly for every ground vector and thus for the ground average. To carry the low cutoff through weak convergence of the transfer spectral measures, take a continuous majorant of the desired low-energy indicator supported below the slightly larger threshold $(4-\varepsilon/2)s_l/a_t$ and apply the finite-volume bound there. With the preceding upper exponential moment, this proves for the normalized one-square vector at every fixed-spacing spatial subsequential limit
$$
 \Big\|\mathbf1_{\{a_tH\,\notin\,[(4-\varepsilon)s_l,(4+\varepsilon)s_l]\}}
              \psi_l\Big\|^2\le C_\varepsilon e^{-c_\varepsilon s_l}
 \qquad(l\ge A_\varepsilon\beta).
$$
One may use slightly nested windows to cover either endpoint convention. There is also a norm statement,
$$
 \lim_{l/\beta\to\infty}
 \big\|(a_t H/s_l-4)\psi_l\big\|=0 .
$$
Indeed the squared integrand costs at most $\varepsilon^2$ inside the window, and at most a fixed constant times the exponentially small exceptional probability while $a_t H\le8s_l$. Above $8s_l$ the earlier moment $\langle e^{a_tH}\rangle_{\psi_l}\le e^{5s_l}$ for large $l/\beta$ and the decreasing supremum of $(x/s_l-4)^2 e^{-x}$ on $x\ge8s_l$ give a contribution at most $16e^{-3s_l}$. Then take $\varepsilon\downarrow0$. The resulting approximation controls energy relative to $s_l$; it does not assert a sharp eigenvalue at any finite $l$ or an absolute-width spectral gap.
