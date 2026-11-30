# Opposite positive-endpoint Ward signs at the rest-energy rate

Issue 149, Wilson–Majorana B08.3.4. Independent calculation by OpenAI Codex for Li Botao on input `1c0e142`. Fix the positive bare endpoint $m=1/2592$, $M=\log(1+m)$, $h=\sinh M$, $3\mid N$, $t=N/3$ and $\beta=4\log N$. For each fixed $z<h$, there are gauge-, center- and spacetime-translation-invariant open restrictions of positive Haar measure on which the original fitting determinant $\widehat\delta$ is positive, and

$$
  N\left|P/\widehat\delta-z\right|\longrightarrow0 .
  \tag{1}
$$

The two independent histories use the same restriction. Its normalized determinant has exponential rate $-2M/3$ per $N$, including for $z=0$. Choosing $z=-h/2$ and $z=h/2$ gives opposite numerator signs at this same rate with positive determinant. The fundamental representatives have Wilson action tending to $1/4$. No estimate of the unrestricted complement follows.

## Original two-frequency field

Use the [three-layer pulse](../physical_period/pulse_orbit_mass.md) with magnetic frequency $p_1=2\pi/N$ along direction one and electric frequencies $p_1,p_2=4\pi/N$ along direction three. Put $\varepsilon=N^{-2}/\sqrt\beta$. The direction-two link is $\exp[-i\sigma_3\phi(j)]$, $j=x_1$, with successive angle increments $\arcsin[\varepsilon\sin(p_1 j)]$. The time link on layer $l$ has the same Cartan form at $j=x_3$, with increments

$$
 \arcsin\!\left[\varepsilon\{v_l^{(1)}\sin(p_1 j)+L_N v_l^{(2)}\sin(p_2 j)\}\right].
$$

Both layer sequences equal one at $0,t+2$, and vanish outside $0,t-2,t+2$. Their values at $t-2$ are $r_1=1,r_2=0$. The coefficient $L_N\ge0$ is specified below. The angles start at zero. Pairing $j$ with $N-j$ makes each sequence periodic, and bounded $L_N$ gives a uniform link distance from identity at most $C N\varepsilon$. All other links are identity. Only the $12,03$ plaquette planes are active. The sine of each plaquette angle is exactly its specified linear combination, so each of the four-leaf clovers contains only the stated frequencies. At either electric frequency its time multiplier is $(v_l^{(i)}+v_{l-1}^{(i)})/2$. Its three autocorrelations at lags $t-1,t,t+1$ are $r_i/(4N),0,1/(4N)$ for $N\ge36$. Orthogonality over spatial translations eliminates all unequal Fourier pairs and the mixed planes. The neutral Cartan color propagator is exactly free. The reference magnetic plaquette has average $1-\tfrac12\operatorname{tr}U_p$ equal to $\varepsilon^2/4+O(\varepsilon^4)$, by the mean of $\sin^2(p_1j)$. The electric cost is supported on three time layers. Therefore $\beta\sum_{p\;{\rm plaquettes}}(1-\tfrac12\operatorname{tr}U_p)\to1/4$.

Write $P_i,\widehat\delta_i$ for the two vacuum-normalized products divided by $\varepsilon^4$ when the electric plane has only frequency $p_i$ with unit amplitude. Use the [original spin contractions](pulse_orbit_mass.md#original-clovers-and-spin-traces). The magnetic row $S+T$ and the mass row $C$ are independent of the electric profile because its autocorrelation vanishes at $t$. Only the mixing row $T$ changes. Hence the two full products divided by $\varepsilon^4$ are exactly $P_1+L_N^2P_2$ and $\widehat\delta_1+L_N^2\widehat\delta_2$.

For $i=1,2$ put $s_i=1+\cos p_i$, $a_i=2+m-\cos p_i$, $c_i=(a_i^2+1+\sin^2p_i)/(2a_i)$, $E_i=\operatorname{arcosh}c_i$, $q_i=e^{-E_i}$, $y_i=2\sinh E_i$, and $w_i=(a_i-c_i)/\sinh E_i$. The original antiperiodic propagator at lag $u$ gives

$$
 V_{i,u}=\frac{q_i^u+q_i^{N-u}}{a_i(1+q_i^N)},\qquad
 y_i J_{i,u}=\frac{q_i^u-q_i^{N-u}}{a_i(1+q_i^N)} .
$$

In units of $\varepsilon^2$ the exact rows for mode $i$ are

$$
\begin{aligned}
 S+T&=-s_1(y_1^2J_{1,t},\ y_1w_1V_{1,t}),\qquad
 C=2s_1(y_1w_1J_{1,t},\ V_{1,t}),\\
 T&=\frac{s_i}{4N}\big(-(V_{i,t+1}-r_iV_{i,t-1}),\
                 y_iw_i(J_{i,t+1}-r_iJ_{i,t-1})\big).
\end{aligned}
$$

Let $X_i=q_i-r_i/q_i$. Each $E_i=M+O_m(N^{-2})$ by smoothness in $1-\cos p_i$ at $m>0$, and $E_i\ge M$ since $a_i\ge1+m$. Also $X_1\to-2h$, $X_2\to e^{-M}$. At each marked lag the backward image divided by the forward image is bounded by $C_m e^{-Mt}$. In $P_i=(S_2+T_2)T_1-(S_1+T_1)T_2$ and $\widehat\delta_i=C_1T_2-C_2T_1$, substitution yields

$$
\begin{aligned}
 \widehat\delta_i&=\frac{s_1s_i q_1^t q_i^t}
             {2N a_1a_i(1+q_1^N)(1+q_i^N)}
       \big[(1+w_1 w_i)X_i+O_m(e^{-Mt})\big],\\
 \frac{P_i}{\widehat\delta_i}
   &=\frac{y_1}{2}\frac{w_1+w_i}{1+w_1w_i}+O_m(e^{-Mt}).
\end{aligned}                                                     \tag{2}
$$

In particular $Ne^{2Mt}\widehat\delta_1\to-8h/(1+m)^2$, $Ne^{2Mt}\widehat\delta_2\to4e^{-M}/(1+m)^2$. Both ratios in (2) tend to $h$. Their difference to fourth order in the spatial frequencies is essential. Since $1-w_i^2=\sin^2p_i/\sinh^2 E_i$ and $w_i\to1$,

$$
 N^2(1-w_1^2)\to\frac{4\pi^2}{h^2},\qquad
 N^2(w_1-w_2)\to\frac{6\pi^2}{h^2}.
$$

Subtracting the fractions in (2) gives

$$
 N^4\left(\frac{P_1}{\widehat\delta_1}-\frac{P_2}{\widehat\delta_2}\right)
 =\frac{N^4 y_1(1-w_1^2)(w_1-w_2)}
          {2(1+w_1^2)(1+w_1w_2)}+O_m(N^4e^{-Mt})
 \longrightarrow\frac{6\pi^4}{h^3}.                              \tag{3}
$$

For each sufficiently large $N$, prescribe the exact finite-volume amplitude

$$
 L_N^2=-\frac{P_1-z\widehat\delta_1}{P_2-z\widehat\delta_2}
       \longrightarrow 2he^M>0 .
$$

This gives $P=z\widehat\delta$ on the representative after the original full translation average. Its vacuum-normalized determinant divided by $\varepsilon^4$ equals

$$
 (-\widehat\delta_1)\,
 \frac{P_1/\widehat\delta_1-P_2/\widehat\delta_2}{P_2/\widehat\delta_2-z}.
$$

Consequently, on the representative and on the restrictions constructed below, with $Z$ the actual respective vacuum,

$$
 \lim_{N\to\infty}\frac{N^5 e^{2Mt}}{\varepsilon^4}
         \frac{\widehat\delta}{Z^2}
       =\frac{48\pi^4}{(1+m)^2h^2(h-z)}>0 .                         \tag{4}
$$

## All center lifts and open restrictions

Use a sup-link chord tube of radius $\rho=N^{-12}$ about the representative and saturate it under spacetime translations, gauge transformations and arbitrary fundamental link signs. The corresponding open set has positive Haar measure at every cutoff. At $m>0$ the oriented Pfaffian is positive everywhere and invariant under link signs. On an unflipped field in the original tube each plaquette half-trace is at least $1-C\varepsilon^2$. This follows from the chord bound $C\rho$ on each perturbed plaquette and its distance $C\varepsilon$ from identity. The relative Wilson factor of any exact set of negative faces is a product of its face prices, each at most $x=\exp[-2\beta(1-C\varepsilon^2)]\le2N^{-8}$ eventually. Each exact set has the same lift multiplicity. The all-positive relative weight is one. Dropping the exactness condition on the other faces gives a single-face defect probability at most $x(1+x)^{6N^4}\le C N^{-8}$. For every source and sink pair of clover leaves the expectation of their center-sign product then differs from one by at most $C N^{-8}$, uniformly in the unflipped field. Gauge and translation saturation preserve these bounds with the positive lift chosen in the corresponding frame.

For the original massive inverse $G$ at any field, its intersheet operator norm obeys $\|G(u,0)\|\le e^{-Md_N(u)}/m$, with $d_N$ the minimum periodic distance. Indeed the [spatial-block series](positive_endpoint_parity.md#the-two-temporal-spin-closures-on-a-fixed-gauge-field) has vanishing compressed terms before hop order $d_N(u)$. For the center correction at a fixed source, sum the absolute values of the individual matrix elements over the $N^3$ sink sites. Cauchy–Schwarz costs at most $N^{3/2}$ times the intersheet norm, up to fixed spin and color dimensions. Every unflipped clover leaf is bounded by $C\varepsilon$. Center averaging thus perturbs each of the six vacuum-divided and translation-averaged rows by at most $C_m\varepsilon^2 e^{-Mt}N^{-13/2}$, including both neighboring lags.

Between the unflipped tube and its central field the Wilson matrix changes by $C\rho$ in each of its three temporal diagonals. The resolvent identity, the intersheet bound and the triangle inequality for $d_N$ give $\|\Delta G(u,0)\|\le C_m N\rho e^{-Md_N(u)}$. The one-hop displacements in the three diagonals cost at most $e^M$. A clover endpoint changes by at most $C\rho$. The same spatial Cauchy–Schwarz sum bounds the change of a vacuum-divided row by $C_m e^{-Mt} N^{3/2}(\varepsilon\rho+N\varepsilon^2\rho)$, which is at most $C_m\varepsilon^2 e^{-Mt}N^{-13/2}$ for all large $N$.

The invariant restriction permits the full origin average of each physical point-source row by transporting its thermal seam. Integrate the Wilson-weighted finite center average first, or equivalently average its numerator and vacuum over the finite link-sign group inside the invariant domain and then divide. The resulting normalized rows are positive-weight averages of the center-integrated rows just bounded. Each reference row is bounded by $C_m\varepsilon^2 e^{-Mt}$ from its exact formula. The original independent history products $P/Z^2,\widehat\delta/Z^2$ therefore each differ from their translation-averaged representative values by at most $C_{m,z}\varepsilon^4 e^{-2Mt}N^{-13/2}$. Dividing by (4) gives (1), including the zero target. [Spin and residue replay](check_soft_pulse_signs.py)

## Negative endpoint with positive determinant

At the fixed negative endpoint $m=-1/2592$ take $M=-\log(1+m)>0$, $h=\sinh M$ and the same two spatial frequencies, layers, stiffness and radii. For each fixed $z>-h$ use the same exact amplitude formula above with the negative bare mass. Now $w_i\to-1$. The limits of $Ne^{2Mt}\widehat\delta_i$ are unchanged as formulas in $m,M,h$, while the two ratios tend to $-h$ and $N^4(P_1/\widehat\delta_1-P_2/\widehat\delta_2)\to-6\pi^4/h^3$. These follow from (2), $N^2(1-w_1^2)\to4\pi^2/h^2$ and the negative limit of $w_1+w_2$ in computing $w_1-w_2$ by the difference of their squares. Hence $L_N^2\to2he^M$ and the limit in (4) is $48\pi^4/[(1+m)^2h^2(h+z)]>0$.

On this negative endpoint the [uniform near-identity intersheet estimate](soft_pulse_mass_cap.md#uniform-control-of-all-masses-and-center-lifts) supplies the reference and perturbed inverses and the positive oriented Pfaffian, since its proof only uses the $C/(N\sqrt\beta)$ link bound. The center and tube product errors remain $C_{m,z}\varepsilon^4 e^{-2Mt}N^{-13/2}$. Thus (1) also holds here. These two-mode events may depend on the selected endpoint and $z$. The [single-mode calculation](soft_pulse_mass_cap.md) gives a common event with both correctly ordered endpoint signs and a simple zero inside the cap.
