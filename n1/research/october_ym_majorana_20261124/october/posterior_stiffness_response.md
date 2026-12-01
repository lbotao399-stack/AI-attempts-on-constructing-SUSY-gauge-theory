# Response of the October tag distribution to the outgoing stiffness

Issue 85. Li Botao, human operator, OpenAI Codex. On the original October step fix the fine field $U$ and coarse field $V$. Write $t$ for the joint site-frame and bond-predictor choice, $Q_t$ for its predicted coarse field, and $p$ for the October kernel penalty. Its outgoing energy is
$$
 E_t=p\sum_{e\;\mathrm{coarse\ bonds}}
                 \operatorname{price}(V_e Q_{t,e}^{-1}) .
$$
The absolute normalization of the Haar noise cancels in the conditional tag average: the weights are proportional to the published likelihood of $t$ times $e^{-\beta E_t}$. For any real tag readout $F_t$ independent of $\beta$,
$$
 \frac{d}{d\beta}\mathbb E[F_t\mid U,V]
 =\mathbb E[F_t\mid U,V]\cdot \mathbb E[E_t\mid U,V]-\mathbb E[F_t E_t\mid U,V].
$$
In particular the conditional energy derivative is negative precisely when some positive-likelihood tag has energy different from its conditional mean, and is zero otherwise. The result holds for every real $\beta$. The original noise normalization, positivity of the finite sum, differentiation and strictness criterion are [proved in Lean](OctoberPosteriorResponse.lean).

**An integrated lower bound without a volume factor in its exponent.** Specialize to fundamental $SU(2)$ with $z=\beta p\ge0$, $p>0$, and $\operatorname{price}(VQ^{-1})=1-V\cdot Q$ for unit quaternions. Given the site frames $r$, let $\delta_{r,e}$ be the Euclidean diameter of the predictions on bond $e$ over bond tags of positive prior weight. Denote their prior quaternion variance by $\operatorname{Var}(Q_{t,e}\mid U,r)=\mathbb E[|Q_{t,e}-\mathbb E Q_{t,e}|^2\mid U,r]$. With $V$ drawn from the *original* output kernel at $U$,
$$
 \mathbb E_{V\mid U}\operatorname{Var}(E_t\mid U,V)
 \ge \frac{p^2e^{-1/4}}{23040\pi(1+z)}
 \mathbb E_{r\mid U}\!
 \sum_{e\;\mathrm{coarse\ bonds}}
 e^{-2z\delta_{r,e}^2}\operatorname{Var}(Q_{t,e}\mid U,r).
 \tag{1}
$$
The expectation over $r$ is in the original frame law. The bound uses each bond's own predictor dispersion; a deterministic selected predictor contributes zero.

Given $U,r$, the bond tags are independent with their original predictor masses and the outgoing links have separate translated Haar kernels. They therefore remain independent conditional on $U,r,V$, with their respective one-bond posteriors. The conditional variance decomposition first retains just $\mathbb E[\operatorname{Var}(E_t\mid U,r,V)\mid U,V]$, then averaging $V$ puts $r$ back in its prior law. The retained variance is the sum of the one-bond variances times $p^2$.

On one such bond choose a supported prediction $Q_0$. In tangent coordinates $V=\sqrt{1-|y|^2}Q_0+y$, $y\perp Q_0$, take $|y|\le R=1/(4\sqrt{1+z})$. The unit quaternion Haar element there is $d^3y/(2\pi^2\sqrt{1-|y|^2})$. Every supported prediction $Q$ satisfies
$$
 z(1-V\cdot Q)\le z(|V-Q_0|^2+\delta_{r,e}^2)\le1/8+z\delta_{r,e}^2 .
$$
The one-link Haar integral of $e^{-z(1-V\cdot Q)}$ is at most $3(1+z)^{-3/2}$. It is at most one for $z\le1$. For $z\ge1$ its price density is $(2/\pi)\sqrt{x(2-x)}$ on $0\le x\le2$, giving an upper bound $\sqrt{2/\pi}z^{-3/2}$. On the cap the marginal density is thus at least $(1+z)^{3/2}e^{-1/8-z\delta_{r,e}^2}/3$, and the posterior mass of each tag is at least $e^{-1/8-z\delta_{r,e}^2}$ times its prior mass, since the unnormalized price exponential is at most one. Taking the infimum over scalar centers bounds the conditional variance below by this latter factor times the prior variance of $V\cdot Q$.

For every quaternion vector $a$, symmetry cancels the tangent-normal cross term and gives
$$
 \int_{|y|\le R}(V\cdot a)^2\,dH(V)
 \ge \frac{2R^5}{15\pi}|a|^2 .
$$
Indeed the integral of $y_1^2$ over the Euclidean ball is $4\pi R^5/15$, and $(1-R^2)$ times the volume bounds the normal component before division by $2\pi^2$. Apply this to the difference of two independent prior predictions and use the half-mean-square formula for variance. The cap and the two lower bounds give (1).

**Shared site frames also contribute.** The whole prior variance of the predicted link, including randomness of its endpoint frames, satisfies
$$
 \mathbb E_{V\mid U}\operatorname{Var}(E_t\mid U,V)
 \ge \frac{p^2 e^{-16z}}{12}
        \sum_{e\;\mathrm{coarse\ bonds}}\operatorname{Var}(Q_{t,e}\mid U).
 \tag{2}
$$
By definition each connector uses just its two endpoint frames, the fixed fine path and its own bond tag. The site frames are independent given $U$. Properly color each spatial-time coordinate cycle of length at least two with at most three colors in $\mathbb Z/3\mathbb Z$ and add the four colors modulo three. Every oriented coarse bond has different endpoint colors, including across periodic seams. Fix a color and reveal all frames outside it. The unexposed vertex stars have disjoint bond sets and independent inner frames and independent bond draws. They remain conditionally independent after observing $V$: every likelihood is a product of the star likelihoods and the other single-bond likelihoods.

For a star with $b\le8$ bonds let $\pi$ be its remaining tag law before observing the links, conditional on the revealed frames. For an output value on this star the unnormalized posterior variance of the star energy divided by $p^2$ is
$$
 \inf_{a\in\mathbb R}
 \int \left(\sum_{e\;\mathrm{star\ bonds}} V_e\cdot Q_{t,e}-a\right)^2
            \prod_{e\;\mathrm{star\ bonds}} k_z(V_e,Q_{t,e})\,d\pi(t).
$$
Here the constant $b$ in the star price has disappeared in the scalar minimization. Each normalized one-link density $k_z$ is at least $e^{-2z}$ with respect to probability Haar. Take out $e^{-2bz}$ before the infimum. Integrating the remaining variance against independent Haar outputs kills every cross term and gives $\frac14\sum_e\operatorname{Var}_\pi(Q_{t,e})$, by quaternion isotropy. Expectation over the revealed frames gives this lower bound for each color separately. For a bond with endpoints $x,y$, the sum over its two endpoint colors includes the prior variance averaged conditionally on the frame at $x$ and the one averaged conditionally on the frame at $y$. These add to at least the original variance: the two centered conditional expectations are orthogonal in $L^2$ by independence of the endpoint frames, and their sum is an orthogonal projection of the centered link prediction. Averaging the three color bounds proves (2). At side one take the single star of four distinct directed bonds. At $z=0$ the exact loss equals $p^2\sum_e\operatorname{Var}(Q_{t,e}\mid U)/4$ by the same independent Haar calculation without revealing frames.

There is a stronger local estimate when the full supported predictions have small diameter. For each $e$ let $d_e$ be the largest supported prediction diameter (over *all* frames and bond tags at $U$) among the bonds meeting either endpoint of $e$. Then
$$
 \mathbb E_{V\mid U}\operatorname{Var}(E_t\mid U,V)\ge
 \frac{p^2}{320(1+z)}
 \left(\frac{e^{-1/8}}{288\pi}\right)^8
 \sum_{\substack{e\;\mathrm{coarse\ bonds}\\d_e\le1/2}}
      e^{-8z d_e^2}\operatorname{Var}(Q_{t,e}\mid U).
 \tag{3}
$$
For a star contributing a selected bond, use the preceding tangent cap of radius $R$ on every one of its bonds, centered at any supported prediction for that bond. The product likelihood times Haar dominates uniform probability on these tangent balls times $(e^{-1/8}/(288\pi))^b\exp[-z\sum_{e'}\delta_{e'}^2]$, where $\delta_{e'}$ bounds the corresponding prediction diameter. The factor follows from the tangent volume $4\pi R^3/3$ and the bound on the single-link density. In the half-squared-difference formula for the variance let $a_{e'}$ be the difference between two joint tag predictions on that bond. The odd tangent terms in $\sum V_{e'}\cdot a_{e'}$ are orthogonal to each other and to the sum of the even parts. Each contributes $R^2|(a_{e'})_\perp|^2/5$ to its mean square. Since the midpoint of the two predictions is orthogonal to their difference, $|Q_{0,e'}\cdot a_{e'}|\le\delta_{e'}|a_{e'}|$. Every retained term with $d_e\le1/2$ thus gains at least $3R^2|a_e|^2/20$, and the full star diameter sum is at most $8d_e^2$ for that term. Divide the three-color sum by three as above. The side-one case follows with the same smaller constant from its one star. In particular a bound on $z d_e^2$ suffices to retain the full frame and bond variance of that edge with a cost of order $1/(1+z)$.

**Information visible in the output.** The likelihood derivative of the joint tag and output law is its density times $-E_t+\mathbb E[E_t\mid U]$. The derivative of the marginal log density of $V$ is its conditional mean given $U,V$. Hence the difference between the joint and output Fisher information (the mean squared log-density derivatives) is exactly the left side of (1). If there are $b$ coarse bonds, the joint information at $U$ is
$$
 b p^2\frac{d^2}{dz^2}\log\!\left(2e^{-z}I_1(z)/z\right).
$$
Conditional on the tag predictions the $b$ prices have the same independent noise law, so their total variance is independent of $U$ and the tags. The value at zero is $bp^2/4$. Two supported prediction fields which differ on any bond have distinct total energies for Haar-almost every $V$: their difference is a nonconstant linear functional on the quaternion of that bond after the other outputs are fixed, and every level has zero Haar measure. Thus integrated information loss is strictly positive exactly when the supported predictions contain two distinct configurations. This calculation concerns the October channel at a fixed fine input. Coupled Wilson mass tuning still requires the original signed Ward response at the same physical coupling.

Replay the seven declarations with `replay_october_endpoints.py --posterior-response` and the frozen submission. Two builds produced the same proof object. [Replay receipt](october_posterior_response_replay.json)
