# Scope review of the finite-cutoff plaquette inverse

Independent AI review by OpenAI Codex for Li Botao. Fix a finite cubic $SU(2)$ Wilson lattice, temporal period $N\ge1$, positive temporal stiffnesses, the antiperiodic Majorana time seam and a real mass $m>-1$. The same specified spatial plaquette on each slice carries the defect $X=1-\operatorname{tr}_{\mathbf2}(U_P)/2$. Let $Z_m(h)$ include the full factor $e^{-hX}$ per slice with the original oriented Pfaffian. The physical transfer $T$ at $h=0$ is positive, injective and trace class. [Finite transfer and strict variance](static_plaquette_response.md) · [Canonical normalization](wilson_majorana_transfer_compression.md)

For $\sigma\in\{-1,1\}$ put $Y=\sigma X$, $M=\max Y$ and $T_s=e^{sY/2}Te^{sY/2}$. The all-identity configuration gives $X=0$. For side at least two, setting one of the four plaquette links to $-I$ and the others to $I$ gives $X=2$. On the one-site torus the commutator of $i\sigma_1$ and $i\sigma_2$, with $\sigma_1,\sigma_2$ the first two Pauli matrices, is $-I$. For every $\epsilon>0$ the invariant open set $Y>M-\epsilon$ thus has positive product Haar measure. Its normalized indicator tensored with the fully occupied color singlet gives a unit physical vector $\psi$. Put $c=\langle\psi,T\psi\rangle>0$. Evaluating $T_s$ on the normalized $e^{-sY/2}\psi$ and applying the Schatten norm bound to its two spatial factors gives, for $s>0$,

$$
c^N e^{Ns(M-\epsilon)}
\le \|T_s\|^N
\le \operatorname{Tr}T_s^N
\le e^{NsM}\operatorname{Tr}T^N .
$$

Consequently $p(s)=N^{-1}\log Z_m(-\sigma s)$ satisfies $p(s)/s\to M$. Convexity and the positive thermal trace give $(p(s)-p(0))/s\le p'(s)=\langle Y\rangle_{m,-\sigma s}\le M$. Hence $\langle X\rangle_{m,h}\to 0$ as $h\to+\infty$ and $\langle X\rangle_{m,h}\to 2$ as $h\to-\infty$.

At finite cutoff the oriented Pfaffian is polynomial in $m$. The compact gauge integral of this polynomial times the source exponential is jointly entire in complex $m,h$, by uniform bounds on compact parameter sets. At every real $m>-1$ and real $h$, $Z_m(h)>0$ and the one-slice variance in the injective thermal state is strictly positive. Thus $\langle X\rangle_{m,h}=-N^{-1}\partial_h\log Z_m(h)$ is real analytic and $\partial_h\langle X\rangle_{m,h}<0$ everywhere. Each target in $(0,2)$ has exactly one real $h$. Local real-analytic inverses agree by uniqueness, giving one real-analytic inverse on $(-1,\infty)\times(0,2)$ at this cutoff. This varies the marked spatial coefficient while the temporal transfer and remaining stiffnesses are held fixed.

## Three uniform spatial sources

Write $V_s$ for the spatial site count and $E$ for the vector whose entries are the sums of $1-q_P$ over the $V_s$ plaquettes in each of the three spatial planes. With spatial translations preserved, $\langle E\rangle/V_s$ gives one plaquette mean for each orientation. For positive site-dependent temporal stiffnesses the same calculation gives the three spatial averages.

Every corner $c\in\{0,2\}^3$ occurs as $E/V_s$ on a periodic configuration. In each spatial direction assign one constant link from $I,i\sigma_1,i\sigma_2,i\sigma_3$. Its commutator with another constant link is $-I$ precisely for two distinct nonidentity choices. Up to permuting directions, triples for zero, one, two and three negative planes are $(I,I,I)$, $(I,i\sigma_1,i\sigma_2)$, $(i\sigma_1,i\sigma_2,i\sigma_2)$ and $(i\sigma_1,i\sigma_2,i\sigma_3)$. This construction includes odd spatial periods.

For each corner choose a unit physical vector $\psi_c$ supported on $\|E/V_s-c\|_\infty<\epsilon$ as above and put $b_c=\langle\psi_c,T\psi_c\rangle>0$. For the vector of spatial stiffness changes $h\in\mathbb R^3$, test $e^{-h\cdot E/2}Te^{-h\cdot E/2}$ on the normalized $e^{h\cdot E/2}\psi_c$. With $P(h)=(NV_s)^{-1}\log Z_m(h)$, this gives
$$
P(h)+h\cdot y\ge
\max_{c\in\{0,2\}^3}h\cdot(y-c)-\epsilon\|h\|_1
+V_s^{-1}\min_{c\in\{0,2\}^3}\log b_c .
$$
For $y\in(0,2)^3$ the maximum is at least $\|h\|_1$ times the distance from $y$ to the nearest cube face. Choosing a smaller $\epsilon$ proves coercivity. For every nonzero $u\in\mathbb R^3$, two realized corners give different $u\cdot E$, so the positive one-slice variance makes $u^T\nabla^2P(h)u>0$. The unique minimizer satisfies $-\nabla P(h)=y$. The faithful physical thermal state gives $0<\langle E_{ij}\rangle/V_s<2$ in each plane. Joint real analyticity and the invertible Hessian give a unique real-analytic inverse in $(m,y)$ on $(-1,\infty)\times(0,2)^3$, with the temporal couplings held fixed. [Directional variance](static_plaquette_response.md)
