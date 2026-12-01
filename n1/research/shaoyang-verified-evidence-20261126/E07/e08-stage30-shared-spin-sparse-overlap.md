# E08 shared-spin overlap: exact physical center cost and a sparse two-row seed

Scope: side-$3$ spatial compact Wilson–Majorana transfer, original signed thermal denominator, one spatial source slice and the same fixed spin coordinate $h=0$ in both authenticated $A_3$ and $O_T$. This is a finite actual transfer selection rule and a concrete proposed pair of matrix elements, not a computed transition determinant.

## Sparse physical trial states

Let $x=(0,0,0)$, $y=x+\hat3$, and choose the Gauss-singlet even trial $u$ given by the gauge-adjoint transport from $x$ to $y$ coupling two same-spin coherent particles as in [the previous note](./e08-stage30-physical-low-energy-rank.md). It has link spin 1 on $e_0=(x,3)$ and 0 elsewhere, with the trivial individual-link center character. Set $v_T$ proportional to the undressed $O_{T,h=0}u$, projected to that same link-spin pattern. The exact tested nonzero output coordinate $((0,3,10),-2)$ uses $h=0$, and the projection is redundant because $O_T$ introduces no gauge function. This is an odd Gauss-singlet trial vector, not an eigenvector.

For $v_A$, apply the undressed $A_{3,h=0}$ and retain the summand $+\nabla_1 F_{12}$ using its forward derivative transport $e_1=(x,1)$ and positive plaquette $P$ based at $x+\hat1$ in the $12$-plane. Keep the trial pattern $j(e_0)=j(e_1)=1,\ j(e)=1/2$ for $e\in\partial P$, and 0 otherwise. Those six links are distinct even on side 3. Only the forward $e_1$-transported clover word contributes to this undressed spin/center pattern: the backward derivative could read the same plaquette on the torus but carries the other external transporter and is orthogonal; the $2$-direction derivative has different clover/transport slots. The color-3 clover and color-1 spectator avoid Pauli blocking and $(\gamma_2 X_+)_{h=0}=(1,0)$ in the exact checked coherent basis. The resulting odd Gauss-singlet symbol vector is therefore nonzero. Both rows can now be tested against both actual source-marked transfer kernels, not replaced by the symbol pairing.

Write the actual matrix entries
$$
W_{ri}=\langle v_r,D_i u\rangle=\kappa_r\kappa_u\int dU\,v_r(U)^*\,v(U)M_i(U)u(U)
$$
after fixed orientation/normalization of the trial functions, where $r\in\{T,A\}$, $i\in\{T,A\}$, $M_i$ is the actual source-differentiated coherent/Berezin matrix, and $v$ is the spatial Wilson multiplier. All gauge factors of $K^{1/2}$ pull outside **exactly** by the spin pattern. If $k_j=I_{2j+1}(\beta)/I_1(\beta)$, then $\kappa_u=\kappa_T=\sqrt{k_1}$, $\kappa_A=k_1 k_{1/2}^2$. Thus the two row factors $\kappa_T\kappa_u=k_1$ and $\kappa_A\kappa_u=k_1^{3/2}k_{1/2}^2$ have respective onset $O(\beta^2)$, $O(\beta^5)$. Do not mistake suppression of the artificial trial row at small positive $\beta$ for absence of a physical operator. Spin averaging is optional only if it uses the same proper spatial symmetry projection for both columns and both rows. The test here is the single common spin coordinate, not a claim about a whole irreducible multiplet.

## Exact finite obstruction for diagonal gauge-label choices

For each spatial plaquette write $\tau_Q=\operatorname{tr}_{\bf2}U_Q/2$ and $v=e^{-L}\exp(\sum_Q\alpha_Q\tau_Q)$ with $L=\sum_Q\alpha_Q$, using the actual spatial Wilson coefficient $\alpha_Q\ge0$. Each spatial link center flip changes the sign of four incident plaquette traces and leaves the spatial Majorana dressing $M_T$, $M_0$ unchanged. Each $A_3$ clover summand transforms by its plaquette's four-link character. For any integral with fixed external individual center characters, only the Fourier character of $v$ that completes the product to the trivial character contributes. This statement is exact on the actual compact gauge Hilbert space; it includes the coherent fermion dressing and is not a replacement of $v$.

For the $v_T,u$ row, $O_T$ uses the trivial Fourier character, but every $A_3$ summand needs its own nontrivial plaquette character. For the $v_A,u$ row, $O_T$ needs the $P$-character, whereas precisely $A_3$'s $P$-summands need the trivial one. This yields an actual sparse integration plan; at weak spatial action no $P$-odd component can be obtained from the adjoint tensor dressing itself. For the actual normalized $v$ at finite coupling, for any $P$-odd integrand test $f$ and any $e\in\partial P$,
$$
\left|\int vf\right|
\le \tanh\!\left(\sum_{Q\ni e}\alpha_Q\right)\int v|f| .
$$
To prove it, pair $U$ with the single flipped $U^e$ under product Haar; only $(v-v')/2$ survives in the numerator, while $\int v|f|=\int (v+v')|f|/2$. Their ratio is $\tanh(|\log(v/v')|/2)$ and at most the stated quantity. This bound is independent of volume and applies to the actual dressed row. It is useful at strong coupling and nearly useless at weak coupling; it gives no lower margin.

An exact stronger *leading Taylor coefficient* for the whole spatial Wilson multiplier follows from the same characters:
$$
v_P(U)=e^{-L}\left[\alpha_P\tau_P(U)+R_P(U)\right],\qquad
|R_P(U)|\le e^L L^3/6 .
$$
No constant term has the $P$-character. Exactly its own plaquette contributes to the linear term. No quadratic term has the $P$-character: repeated plaquettes are even and two distinct elementary spatial plaquettes on a side-3 cubic torus share at most one link, so their symmetric difference has 6 or 8 links, not 4. The scalar bound is the Taylor remainder of the full physical $v(U)$ and survives contraction by the exact finite-group Fourier projection. This is the actual nonflat conditional four-link source character, not an independent plaquette approximation. In the precise strong-gauge-coupling limit $\beta=0$, the normalized $K$ is the projection to gauge-constant functions on each link; choosing only undisplaced gauge-constant trial states yields an exactly zero $A_3$ column, even with full coherent Majorana dressing. In addition, the transported-pair trial above is annihilated by $K^{1/2}$ in that limit. There is no claim of exact zero at positive $\beta$.

## Reproducible evaluation plan and remaining obligation

1. Compute the actual one-slice $M_i(U)$ by differentiating the same coherent Grassmann kernel as $M_0$ in the original projected temporal-overlap basis. When evaluating isolated Fock coordinates use an ordered complementary Pfaffian coefficient (not an inverse of a possibly singular matrix). Keep the spin $h=0$, two trial state wavefunctions and links fixed across the four entries.
2. For each trial entry restrict the exact joint Wilson harmonics by the [dressed bandwidth](./e08-stage30-dressed-harmonic-bandwidth.md) and individual center character. In an initial strong-coupling falsifier evaluate the diagonal trivial-character contribution and one $P$-character term, with the explicit spatial Wilson remainder and known $K$ row factors. For larger $\beta$, retain more plaquette factors. One exact integral of any polynomial Fock/Wilson Taylor coefficient is given by independent unit-quaternion Haar moments link by link: odd monomials vanish, and $\int_{S^3}\prod_{r=1}^4 q_r^{2n_r}=\prod_r(1/2)_{n_r}/(2)_{\sum_r n_r}$. This is an exact contraction rule, not a proposal to enumerate dense Laurent monomials across 81 links.
3. The finite replay checks the actual periodic plaquette center character support, the selected six distinct links and relevant $A_3$ clover path incidence, and quaternion moments. The four **actual** Gaussian-dressed numerical or symbolic integrals have not been evaluated. A nonzero undressed source action, or a certified finite transition margin without independent physical energy-residual bounds, is not low-energy rank two. Keep the original thermal denominator and the complete E06 ordered/contact block separately.
