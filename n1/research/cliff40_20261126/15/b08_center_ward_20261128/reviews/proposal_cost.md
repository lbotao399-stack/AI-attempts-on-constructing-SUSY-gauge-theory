# Independent review of the temporal proposal variance

Human operator Li Botao. Independent AI reviewer OpenAI Codex, scope_review. Original Wilson–Majorana B08.3, issue 149, input `6e6b8a885167a7d4005d531344b4b8f713c34380`. The coordinating author proposed the comparison with disjoint spatial plaquettes at separated times. I derive below the small-ball and counting bounds, including the signed estimator.

Keep the [two independent temporal-chain proposals and original sign-part estimators](absolute_weight.md). Write $Q$ for their joint probability law, $V=N^4$ for their common lattice volume and $\beta=4\log N$. Either fixed endpoint, either complete kernel and either sign are allowed. Let $X_\pm$ be the corresponding reweighted observable. Its normalized sign law has density $X_\pm/\mathbb E_Q X_\pm$ relative to $Q$. The proved upper action tail gives this law mass at least $1-e^{-V}$ on $S\le CV/\beta$, where $S$ sums all plaquette prices in both histories and $C>0$ is fixed. We bound the proposal probability of this same event.

**Uniform plaquette probability.** Hold all temporal links in the first history fixed. Vertex gauge transformations determined solely by these links set them to identity at time cuts $0,\ldots,N-2$. Gauge-invariant plaquette prices are unchanged. On each spatial bond the resulting update is left multiplication by an independent increment with density proportional to $e^{-\beta(1-\operatorname{tr}P/2)}$. Indeed the original increment is only conjugated by the fixed temporal gauge and its law is central. It is also invariant under inversion. Given the entire spatial field $k$ cuts earlier, a selected spatial plaquette therefore has a translate of the convolution of $4k$ such increments as its conditional law. To verify this, expand the ordered plaquette in the four independent $k$-step bond walks. Inverted walks reverse the order and invert each increment. Moving all previous bond values to the right conjugates the increments by fixed elements, preserving the independent central laws. Disjoint spatial faces with no common bond use disjoint walks and are conditionally independent.

Set $H=100C$. A plaquette of price at most $H/\beta$ lies in a unit-quaternion chord ball of radius $\sqrt{2H/\beta}$ about identity, since $|P-1|^2=2(1-\operatorname{tr}P/2)$. For two independent draws from a translate of the $4k$-increment law, the probability that both lie in this ball is the square of the single probability. On that event their relative product lies within chord distance $2\sqrt{2H/\beta}$ of identity. Its chord radius has the centered $8k$-increment product distribution, since inversion preserves the increment law; a common right translation conjugates the relative product and preserves its distance.

For one increment the accepted variable $\beta(1-\operatorname{tr}P/2)$ has the gamma proposal with shape $3/2$ and unit rate tilted by $\sqrt{\max(0,1-z/(2\beta))}$ at gamma value $z$. This multiplier tends boundedly to one. Its limit is the same gamma law. The independent axis is uniform on the two-sphere. Consequently $\sqrt\beta$ times the vector part of the quaternion converges in distribution to a standard three-dimensional Gaussian: its limiting squared radius is twice that gamma variable. Its scalar part differs from one by a variable bounded in probability times $1/\beta$. For each fixed number of independent increments, multiplying the quaternions adds their vector parts to first order; products of two differences from identity multiplied by $\sqrt\beta$ tend to zero in probability. Thus for $8k$ increments the rescaled chord distance converges to the norm of a centered Gaussian with covariance $8kI_3$.

At squared radius $8H$ the Gaussian distribution has zero boundary mass. Its probability inside this radius is at most the ball volume times its maximum density,

$$
 \frac{4\pi}{3}\frac{(8H)^{3/2}}{(2\pi\,8k)^{3/2}}.
$$

Choose any integer $k>1000H$. This bound is less than $1/512$. For all sufficiently large $N$, the centered $8k$ product probability above is less than $1/256$, so every translated $4k$ law gives conditional probability at most $1/16$ to a price at most $H/\beta$. This estimate is uniform in the previous spatial field and every fixed temporal link.

**Counting disjoint faces.** On each time slice select the $12$-plane plaquettes based at $(2i,2j,x_3)$ for $0\le i,j<\lfloor N/2\rfloor$, with every spatial coordinate $x_3$. These faces share no bond, including for odd period. There are $N\lfloor N/2\rfloor^2\ge N^3/5$ each slice for $N\ge36$. Use times $k,\ldots,N-1$. For $N\ge4k$ there are at least $V/10$ selected faces. If $S\le CV/\beta$, at most $V/100$ selected faces have price greater than $H/\beta$. At least half of the faces are cheap in at least one residue class of the time coordinate modulo $k$. Each such time residue contains at least $N/(2k)$ whole slices, hence at least $L\ge V/(10k)$ selected faces, where $L$ is the count for that residue.

For any prescribed subset in one residue, condition successively at the $k$-spaced times. For its first time condition on the entire field $k$ cuts earlier and all temporal links. For each subsequent time the same conditioning includes all earlier prescribed events. Independence across disjoint faces at each time and the uniform upper bound give probability at most $(1/16)^j$ that all $j$ specified faces are cheap. Taking the union over subsets of at least half the $L$ positions costs at most $2^L(1/16)^{L/2}=2^{-L}$. Finally sum over the $k$ possible residues:

$$
 Q(S\le CV/\beta)\le k\,2^{-V/(10k)} .
$$

Only faces of the first history were needed to bound the combined nonnegative action.

**Variance.** Let $E$ denote $S\le CV/\beta$. Cauchy–Schwarz under $Q$ gives

$$
 \frac{\mathbb E_Q X_\pm^2}{(\mathbb E_Q X_\pm)^2}
 \ge \frac{[\mathbb E_Q(X_\pm\mathbf 1_E)/\mathbb E_Q X_\pm]^2}{Q(E)}
 \ge \frac{(1-e^{-V})^2}{k}\,2^{V/(10k)} .
$$

After subtracting one, each single-pair relative variance is at least $e^{cV}$ for some $c>0$ and all sufficiently large admitted periods. The same lower bound holds for $\operatorname{Var}_Q(X_+-X_-)/(\mathbb E_Q[X_++X_-])^2$. Indeed $X_++X_-=|X_+-X_-|$ pointwise, its normalized law is a mixture of the two normalized sign laws, and subtracting the squared signed mean costs at most the squared absolute mean. The [independent-sampling upper bound](absolute_weight.md) gives $e^{C'V}$ on this scale as well, since $|X_+-X_-|\le M$.

For the mean of $n$ independent pairs the variances divide by $n$. Thus fixed relative root mean square accuracy for either sign, or signed accuracy measured in units of the absolute integral, costs exponentially many independent pairs for this specific temporal-only proposal. The physical endpoint orientation remains open. Additional Map 1.5.0 credit is zero.
