# Logarithmic moments of rooted curvature and the physical terminal rows

Issue #305, C14. Input main __af483e688aa8d02af447e4aa864f995092bcb720__. Li Botao, operator. OpenAI Codex, derivation. Write $\lambda(x)$ for the least rescaled squared adjoint displacement of the three temporal faces in [equation (1) of the three-face estimate](three_temporal_faces.md). For any $0<t<2$ there is a finite $C_t$, independent of the cutoff, such that at sufficiently large $N$
$$
 {1\over Z_0}\int |I|\prod_{\substack{x\\\mathrm{lattice\ sites}}}
       \min(1,\lambda(x))^{-t}\,d\mu_\beta\le C_I e^{C_tV}.             \tag{1}
$$
Here $I$ ranges over the same original physical insertions as in the three-face estimate. At one specified site the sharp threshold for finiteness of the negative moment under the genuine massless vacuum and the complete top measure at fixed sufficiently large cutoff is exactly $t=2$ (divergence at the threshold).

### Restoring every temporal layer

For the Wilson-tilted independent Haar triple, $\Pr(\lambda<u)\le C u^2$ for $0<u<1$ by the single-triple estimate. Integrating this inequality gives $\mathbb E\min(1,\lambda)^{-s}\le1+Cs/(2-s)$ for $0<s<2$. Omit one time layer and use the actual based triples of the temporal sweep, with all three axes kept in the same local color frame. At the $V-N^3$ retained sites their moments multiply under the comparison. Restoring the other gauge factors and the original absolute word costs at most $C_I e^{AV}$ after massless normalization, also for a nonnegative unbounded test by monotone truncation. This works with any chosen omitted layer. Take $s=tN/(N-1)$, which is at most $(2+t)/2<2$ at sufficiently large $N$. Each site occurs in precisely $N-1$ sweeps. The desired full product is the geometric mean of the $N$ retained products with exponent $s$. Hölder's inequality with exponents $N$ on the *same* positive measure $|I|\,d\mu_\beta/Z_0$ proves (1), without a loss in its limiting threshold. In particular the original vacuum expectation of $V^{-1}\sum_x\log^+(1/\lambda(x))$ is bounded uniformly by Jensen. The separately normalized top law has the same property since its integral is at least $2^{-r/2}Z_0$ with terminal rank $r=12\cdot32^4$.

For the one-site upper bound one sweep includes the site, so its finite integral uses the single-triple exponent $t<2$ directly. To prove divergence for $t\ge2$ take an open ball of fine links about identity so small at this fixed $N$ that the thermal overlap Pfaffian, all the collars and the gauge weight have a strictly positive lower bound. The thermal free operator is invertible at finite $N$. In the three positive $4i$ faces rooted at the specified site the three separate links in directions $i$ at $x+\hat 4$ each occur exactly once in only their own face. Replacing these links by the three faces preserves conditional product Haar exactly. The preimage of the open ball in these coordinates contains a product neighborhood of identity for the three faces and for all the other links. Restrict the latter to a smaller positive Haar set. In each face choose a fixed compact angle interval strictly inside this neighborhood and away from zero; the three intervals have positive radial weight and their radii $2\sqrt\beta\sin\theta$ are bounded at this cutoff. For the last two faces require the sine of the angle to the first face's axis to be at most a sufficiently small fixed multiple of $\sqrt u$. Their independent angular measures are each bounded below by $c_N u$. Testing the first axis gives $\lambda(x)\le u$, hence actual mass at least $c'_N u^2$ for all sufficiently small $u$. Since $T_b\ge2^{-r/2}p_0$ the same lower estimate holds for the top law after its own normalization. Integrating $t u^{-t-1}$ proves divergence at and above two. The constants in this one-site lower bound may depend on $N$.

### Compression of covariantly soft spinors by the physical rows

Set $t=1$ in (1). There is a fixed $K$ such that, outside one event with absolute integral at most $C_I e^{-2V}Z_0$ for each stated word,
$$
 \sum_{\substack{x\\\mathrm{lattice\ sites}}}\log^+(1/\lambda(x))\le KV.
$$
The event is defined by this sum alone, independently of the word. For every $0<u<1$ the number of sites with $\lambda(x)\le u$ is then at most $KV/\log(1/u)$. For *any* translated physical terminal grid let $Q_b$ denote its transported coisometric fermion rows. On a set of $n$ fine sites the norm of its restriction is at most $\sqrt n/b^2$ by the [exact disjoint-block row identity](terminal_low_mode_visibility.md). On the other sites use the squared loop estimate (3) of the three-face proof. With $N=32b$ this gives, simultaneously for all spinors $\psi$, all translations and all $0<u<1$,
$$
 \|Q_b\psi\|\le32^2\sqrt{K/\log(1/u)}\,\|\psi\|
       +\sqrt{48\beta/u}\,\langle\psi,L\psi\rangle^{1/2}.              \tag{2}
$$
Here $L$ is the original thermal covariant Laplacian, including its factor $1/2$ in the bond-difference form. Choose $u=1/N$. Composing on the right with the positive square root of $N^{-2}(L+N^{-2})^{-1}$ bounds the second term in operator norm by $\sqrt{48\beta/N}$ since $L/(L+N^{-2})\le1$. Squaring gives, on the same event,
$$
 \sup_{\text{terminal translations}}\!
 \left\|Q_b\,{N^{-2}\over L+N^{-2}}\,Q_b^*\right\|
 \le \left(32^2\sqrt{K/\log N}+\sqrt{48\beta/N}\right)^2.             \tag{3}
$$
The left side is always at most one. Thus its expectation under either the massless vacuum or the complete normalized top law tends to zero with upper bound $C/\log N$. For each fixed $M>0$ the same bound times $1+M$ controls the squared norm of $Q_b$ restricted to the entire spectral subspace $L\le M/N^2$, by spectral ordering. Neither assertion assumes localization, a bound on the rank, or a fixed gauge frame.

For the actual overlap there is an additional term. In the November polar decomposition $H_0=V_{\rm pol}S$ with $S=|H_0|$, the free Wilson mass is one, $L=1+\operatorname{Re}H_0$, $2D=1+V_{\rm pol}$, and $\|S\|\le7$. Thus
$$
 \langle\psi,L\psi\rangle=\langle\psi,(1-S)\psi\rangle
                   +2\operatorname{Re}\langle D^*\psi,S\psi\rangle.
$$
For a unit vector with $\|D\psi\|\le M/N$ the last term has absolute value at most $14M/N$ by normality. If $\|Q_b\psi\|\ge d>0$, choose $u=\exp(-4\cdot32^4 K/d^2)$ in (2). The first term is $d/2$, so $\langle\psi,(1-S)\psi\rangle\ge u d^2/(192\beta)-14M/N$. This applies to every physically visible near-zero spinor of the actual overlap on the retained histories, including exact kernel vectors. The Wilson polar identity and its use for extended modes were supplied independently by Codex reviewer __phase_review__. It identifies the term that must be controlled before (3) can give a bound on the physical fermion propagator.

Signed by OpenAI Codex.
