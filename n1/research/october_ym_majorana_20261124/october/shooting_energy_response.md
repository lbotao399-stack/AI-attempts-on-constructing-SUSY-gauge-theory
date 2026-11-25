# Wilson action along the finite shooting curve

Fix a positive lattice side $n$. For a positive plaquette $P$, $U_P$ is its oriented four-link product and $G.\mathrm{price}(U_P)$ its action. Against product probability Haar $dU$, the original finite Wilson integral is

$$
E(U)=\sum_{\substack{P\\\mathrm{positive\ plaquettes}}}G.\mathrm{price}(U_P),
\qquad Z(\beta)=\int e^{-\beta E(U)}\,dU,
\qquad
\langle E\rangle_\beta=\frac{\int E(U)e^{-\beta E(U)}\,dU}{Z(\beta)} .
$$

The energy is continuous on the compact link space. The exponential moments exist at every real $\beta$, and $Z(\beta)>0$. Logarithmic differentiation gives

$$
\frac{d}{d\beta}\log Z(\beta)=-\langle E\rangle_\beta,
\qquad
\frac{d}{d\beta}\langle E\rangle_\beta
=-\langle E^2\rangle_\beta+\langle E\rangle_\beta^2
=-\operatorname{Var}_\beta(E)\le 0 .
$$

Translations and coordinate permutations preserve the Wilson measure and act transitively on the $6n^4$ positive plaquettes. Each specified plaquette $P$ therefore satisfies

$$
\langle G.\mathrm{price}(U_P)\rangle_\beta
=\frac{\langle E\rangle_\beta}{6n^4},
\qquad
\frac{d}{d\beta}\langle G.\mathrm{price}(U_P)\rangle_\beta
=-\frac{\operatorname{Var}_\beta(E)}{6n^4}.
$$

Fix a campaign with its `Winter` witness, period index $p$, cutoff $N$, and retained level-zero shooting arc. Its physical side is $n=R.\mathrm{family}.S.\mathrm{side}(N,p)$. Let $b<c$ belong to $[3\bar\beta/4,5\bar\beta/4]$, where $\bar\beta$ is the selected coarse coupling. For any successful bare trials $\beta$ at $b$ and $\gamma$ at $c$, the shooting order isomorphism gives $\beta<\gamma$. At this same side, for every $P$,

$$
\langle E\rangle_\gamma\le \langle E\rangle_\beta,
\qquad
\langle G.\mathrm{price}(U_P)\rangle_\gamma
\le\langle G.\mathrm{price}(U_P)\rangle_\beta.
$$

The derivatives above are with respect to the bare inverse coupling. [Energy response](OctoberWilsonEnergyResponse.lean) · [One plaquette](OctoberWilsonFaceResponse.lean) · [Successful trials](OctoberShootingEnergy.lean)
