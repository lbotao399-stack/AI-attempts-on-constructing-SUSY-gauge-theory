# The joint Wilson–Majorana law with sources on outgoing October clovers

Issues 85 and 149. Li Botao and OpenAI Codex, input `b788551152ec8cf83ed6ff660dcc308b465129cb`. At bare mass $-12/(25\beta)$ and $g^2=4/\beta=K_0/\log N$ take the joint original Wilson–Majorana vacuum and one normalized October step at the [exhibited cutoffs](frame_wilson_price.md). Let $B_c$ be the four-leaf clover color vector, now evaluated on the actual outgoing links, with $c$ running over all coarse sites and six planes. Its source is the complex color vector $J_c$ with the original bilinear pairing. Divide the clover by the original $g$ and normalize the source exponential $Z(J)$ by the original signed vacuum. Suppose the outgoing noise stiffness $z\ge\kappa\beta$ for fixed $\kappa>0$.

In the [outgoing mask inequality](outgoing_plaquette_masks.md), denote the fine maximum-coefficient amplification by $B$ and the fine total-coefficient amplification by $D$. The noise maximum and total amplifications are 54 and 36. All four constants are field-independent, and one may use the [ordered-path coefficient](ordered_connector_mask_review.md). For $\tau=\min(1,1/B,\kappa/54)$ the finite-volume bound is
$$
 |Z(J)|\le(1+C_0e^{-c_0\beta^2})
 \exp\!\left(\big[\tau^{-1}+6\log2\,(D+36/\kappa)\big]
                  \sum_{c\;\mathrm{outgoing\ clovers}}|\operatorname{Re}J_c|^2\right).
 \tag{1}
$$

**Rotations and stiffness budget.** Gauge transformations at the coarse centers extend to fine gauge transformations by assigning the identity elsewhere. The marginalized coarse measure, also for the absolute fine Pfaffian, therefore admits independent Haar rotations at its sites. The original covariance of the [October bond predictions](OctoberPredictorTransport.lean), product noise law, and gauge invariance of the fine measure give this invariance before taking any source expectation. At site $x$ put $a_x=\sum_{c\;\mathrm{planes\ at}\ x}|\operatorname{Re}J_c|^2$, $A_x=\sum_{c\;\mathrm{planes\ at}\ x}|\operatorname{Re}J_c|\,|B_c|$ and let $T_x$ sum the 24 incident face prices with their leaf multiplicities. Then $A_x^2\le2a_x T_x$. Local Hölder under a single adjoint Haar rotation gives the [source factor](divided_clover_sources.md) at most $\sinh(A_x/g)/(A_x/g)\le e^{A_x^2/(6g^2)}$, with its continuous value at zero. For $a_x\le 3\tau/2$ use the resulting exponent $\beta a_xT_x/12$. For larger $a_x$ use the deterministic exponent $A_x/g\le a_x/\tau+\tau\beta T_x/8$. The outgoing face tilt before pulling it back is consequently
$$
 \frac{\beta}{12}\sum_{x\;\mathrm{corners\ of}\ P}\min(a_x,3\tau/2).
$$
Its maximum is at most $\tau\beta/2$, and its sum is $2\beta\sum_x\min(a_x,3\tau/2)$, since every site has 24 incident corners. The incoming and noise tilts therefore stay below half their own stiffnesses. Applying $\log c_\beta(s)\le3(\log2)s/\beta$ and its noise analogue proves (1) in original signed units. Gauge-invariant positive norms of undivided fine cofactor insertions can be carried through the same proof when their [original inhomogeneous estimate](inhomogeneous_two_star.md) applies. Their prefactor is that estimate's cofactor prefactor. A fixed color component of a row need not be invariant under these rotations.

**Several fixed steps.** Suppose step $i$ has parameters $B_i,D_i,z_i\ge0$, where the last parameter satisfies $z_i\ge\kappa_i\beta$ with $\kappa_i>0$. For a source at depth $j$ pull its mask back from $j$ to 1. Take
$$
 \tau=\min\!\left(1,\frac1{\prod_{r=1}^j B_r},\
       \min_{1\le i\le j}\frac{\kappa_i}{54\prod_{r=i+1}^j B_r}\right).
$$
In (1) replace $D+36/\kappa$ by $\prod_{r=1}^j D_r+36\sum_{i=1}^j\kappa_i^{-1}\prod_{r=i+1}^j D_r$, where indices enumerate the actual ordered steps. The empty product is one. For fixed step data this is independent of the fine period. For simultaneous sources on $q$ scales, use Hölder with exponent $q$ on the **single** normalized positive absolute joint law. Apply the one-scale absolute exponential estimates to $qJ$ on each marginal and restore the original signed normalization once. Equivalently apply Hölder directly to the same finite positive measure divided by the signed vacuum, retaining a single copy of its common prefactor. The exponent is bounded by $q$ times the largest one-scale coefficient times the sum of the squared real source norms on all marked scales. Nested sites may have the same fine gauge anchor.

**Connected source coefficients.** Let $C$ be the resulting coefficient and $\|J\|$ the Hermitian square-sum norm on the selected clovers. Each linear term of $Z(tJ)$ vanishes by gauge invariance at that scale. For nonzero $J$ take $|t|=(\sqrt{C}\|J\|)^{-1}$. Equation (1) bounds $|Z(tJ)|\le2e$ there at sufficiently large $N$, including complex $t$. Cauchy's coefficient bound and the absence of a linear term give $|Z(tJ)-1|\le e/10$ on the disk with one fifth this radius. The branch $\log Z(0)=0$ then satisfies, for positive integer $k$,
$$
 \left|\left.\frac{d^k}{dt^k}\log Z(tJ)\right|_{t=0}\right|
 \le k![-\log(1-e/10)](5\sqrt C\|J\|)^k .
$$
These are gauge clover sources under the original blocked joint measure. Tuning the physical mass and controlling the complete gluino-source hierarchy require additional estimates. [Independent AI review](outgoing_clover_sources_review.md)
