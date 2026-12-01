# Exponential moments of arbitrary outgoing October plaquettes

Issues 85 and 149. Li Botao and OpenAI Codex. Use the original fundamental $SU(2)$ step with odd ratio $L$, roll order $J$, patch side $d=2(J+3)L+1$ and the [exhibited frame cutoffs](frame_wilson_price.md). Give a positive plaquette $P$ its Wilson price $Y_P(V)=1-\operatorname{Re}V_P$ at the actual outgoing field $V$. The bounds below hold for every sampled choice of site and bond tags at fixed incoming field $U$, including shared frames and self-loops.

**Every site frame.** Write $F_x$ for the sum of the incoming internal plaquette prices in the lifted patch at coarse site $x$. On the fallback branch append a positive edge in axis $i$ to the ordered path from the fixed root. Moving it left across the later route segments charges at most $3(d-1)$ square chords. For a specified face with later axis $j$, the starting edge coordinates before $j$ are fixed. The coordinate in $j$ has at most $d-1$ choices on the opposite side of that face from the fixed root. The coordinates after $j$ have at most $d^2$ choices together, since $i$ precedes $j$. The unused coordinates of the root are fixed throughout. Each face has only one earlier axis and thus occurs in at most $(d-1)d^2$ starting-edge sums. Squaring the chord bound by Cauchy–Schwarz and using $\mathrm{chord}^2=2\,\mathrm{price}$ gives, for every root and order,
$$
 E(h_x)\le M_d F_x,\qquad M_d=3(d-1)^2d^2 .
$$
Here $E(h_x)$ sums internal link prices in the sampled frame. Center normalization preserves every link price. On the minimizing branch the deterministic bound already proved is $E(h_x)\le (50/27)[2\sin^2(\pi/(2d))]^{-1}F_x\le M_dF_x$, since $\sin(\pi/(2d))\ge1/d$ and $d\ge2$. The uniform-root estimate gives a smaller constant for a mean. [Ordered path swaps](axial_root_average.md) · [Minimizing frame estimate](frame_wilson_price.md)

**Every predictor choice of positive tag probability.** For a coarse bond $e=(x,x+i)$ let $Q_u$ be the connector at offset $u$ and $Q_0$ its center value. Both endpoint frames equal identity at their own centers, so $Q_0$ is the straight fine transporter. Here and below the price between unit quaternions is half their squared Euclidean distance. All offsets of positive roll weight satisfy $|u_j|\le J(L-1)/2$ on each of the four axes. Join $0$ to $u$ by the monotone ordered path, of length at most $2J(L-1)$. A transverse step in direction $j$ changes the connector by a chord bounded by the sum of the two endpoint transformed-link chords and the chord of its $L$-by-one strip; in direction $i$ the strip chord vanishes. Each strip chord squared is at most $L$ times its sum of squared plaquette chords. For one monotone path the strips for a fixed $j\ne i$ have distinct lower $j$ coordinates; strips for different $j$ have different plane orientations. The endpoint edges are distinct in each lifted patch. Every strip lies inside both endpoint patches, since the allowed offsets plus longitudinal distance $L$ stay inside the radius $(J+3)L$. Squaring the path sum therefore gives
$$
 \mathrm{price}(Q_u Q_0^{-1})\le H(F_x+F_{x+i}),\qquad
 H=6J(L-1)(M_d+L).
$$
If the predictor samples a roll it returns one such $Q_u$. On the minimizing branch let $P_e$ be the actual best predictor. Its weighted mean squared distance to $Q_u$ is at most that of $Q_0$. The triangle inequality in the weighted mean-square norm then bounds the distance from $P_e$ to $Q_0$ by twice the root mean square distance from $Q_u$ to $Q_0$. This applies also when all unused tags have uniform mass on the whole patch, since each gives the same $P_e$. Thus every actual predictor satisfies
$$
 \mathrm{price}(P_e Q_0^{-1})\le4H(F_x+F_{x+i}).
$$
The argument uses the same chosen site frame on every incident edge. [Original predictor and roll weights][patch] · [Connector strip identity](connector_frame_curvature.md)

**A deterministic face inequality.** Let $\square_P$ be the lifted fine $L$-by-$L$ face square with coarse corners $P$. For a positive coarse bond $e$ let $H_e=V_eP_e^{-1}$ be its original central noise increment. Its price is measured relative to the identity. The direct center transport around $P$ bounds its chord by the sum of the $L^2$ interior fine face chords, by row-by-row cancellation and conjugation. In the boundary product replace the four observed links by their four predictors and then by their four center transports. Inverses preserve the error chord. Squaring these eight errors plus the direct square chord costs a factor nine, yielding
$$
 Y_P(V)\le9 L^2\sum_{f\in\square_P\;\mathrm{faces}}Y_f(U)
  +36H\sum_{e\in\partial P\;\mathrm{edge\ occurrences}}
          \sum_{x\in\partial e\;\mathrm{endpoint\ occurrences}}F_x
  +9\sum_{e\in\partial P\;\mathrm{edge\ occurrences}}\mathrm{price}(H_e).
                                                                    \tag{1}
$$
All sums count their lifted multiplicities. In particular a one-site coarse torus contributes the same noise variable twice along each repeated bond. [October likelihood and central noise][block]

**Original negative running mass.** Give any outgoing faces arbitrary nonnegative coefficients $a_P$. Multiply (1) by $a_P$ and add. Denote the resulting coefficients of fine $Y_f$ and of noise $\mathrm{price}(H_e)$ by $s_f$ and $u_e$, respectively. Take the bare mass $-12/(25\beta)$, $\beta=4\log N/K_0$ for fixed $K_0>0$ on admissible $3\mid N$, and last stiffness $z\ge0$. If $s_f\le(1-\gamma)\beta$ for fixed $\gamma>0$, the absolute physical vacuum and the actual step satisfy
$$
 \mathbb E_{\rm abs,step}\exp\!\left(\sum_{P\;\mathrm{coarse\ faces}}a_PY_P(V)\right)
 \le (1+Ce^{-c_\gamma\beta^2})
       \prod_{f\;\mathrm{fine\ faces}} c_\beta(s_f)
       \prod_{e\;\mathrm{coarse\ bonds}} c_z(u_e).                     \tag{2}
$$
Here $c_z(u)$ is the one-link Haar integral ratio at stiffnesses $z-u$ and $z$, as in the [all-orientation transfer bound](arbitrary_plaquette_transfer.md). In the noise factor this exact positive ratio exists for every real $z-u$, with $I_1(0)/0$ interpreted by its limit $1/2$. On a one-site torus, one marked commutator of weight $a$ has the noise product $c_z(18a)^2$, since its two bonds occur twice apiece. Conditional on the fine field and every predictor, the central increments are independent with that exact Haar density. The bound on their integral is independent of the tag assignments, which then sum to one. Use the same transfer bound for the fine integral. For the absolute undivided fine two-row coefficient with unit vectors at temporal separation $t'$, divided by the original signed vacuum, replace the prefactor in (2) by $C\beta(1+c/\beta)^{-t'}$ for every fixed $0<c<29/100$. The fine cofactor remains inside the original integration. [Inhomogeneous row estimate](inhomogeneous_two_star.md)

For fixed $J,L$, the estimates are extensive in the selected mask. Each fine face belongs to at most $(2J+6)^2(2J+7)^2$ lifted site patches with multiplicity, by counting the available starts modulo $L$ in its two longitudinal and two transverse coordinates. Its center square, if present, occurs once across all coarse faces of that orientation. Each coarse site occurs 48 times as an endpoint of a boundary edge and each coarse bond occurs six times in the oriented face list. Thus $\max_f s_f\le[9L^2+1728H(2J+6)^2(2J+7)^2]\max_P a_P$ and $\max_e u_e\le54\max_P a_P$. Each patch contains $6d^2(d-1)^2$ faces, whence
$$
 \sum_{f\;\mathrm{fine\ faces}}s_f=
 [9L^4+288H\,6d^2(d-1)^2]\sum_{P\;\mathrm{coarse\ faces}}a_P,
 \qquad
 \sum_{e\;\mathrm{coarse\ bonds}}u_e=36\sum_{P\;\mathrm{coarse\ faces}}a_P .
$$
By $\log c_\beta(s)\le3(\log2)s/\beta$ for $s\le\beta/2$ and the same formula at $z$, (2) bounds the probability that all $k$ prescribed outgoing faces have price at least $\delta>0$ by $C\exp[-c_{J,L}\min(\beta,z)\delta k+C_{J,L}k]$. For any fixed number of steps, apply (1) backwards to the fine-face coefficients from the next step. Each step multiplies their maximum and sum by the respective displayed finite constants and contributes its own independent central-noise product. The same probability estimate holds with the minimum over $\beta$ and all step stiffnesses and with constants depending on the fixed step data. This controls the discarded parts of the two independent Ward histories; a signed comparison within the retained event is still required.

[patch]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Patch.lean#L153-L182
[block]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Block.lean#L35-L73
