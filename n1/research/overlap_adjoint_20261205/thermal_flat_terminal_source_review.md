# Review of the complete terminal source on thermal flat fields

Issue #305, adjoint overlap C14/C18. I checked [the flat terminal-source proof](thermal_flat_terminal_source.md), Git blob `6b5c33471a3cd7ac912cfec79720e10bd2ea0866`, SHA-256 `d76e6bdbbd223bfe9c77a96f08f4763f43b931dc309835265fba0967375beff4`.

**Normalization.** At an invertible flat field the source is $T_b=c_b^{r/2}\operatorname{Pf}(C[D+(bc_b)^{-1}Q_b^TQ_b])$. The determinant lemma cancels the factor $c_b^{r/2}$ into the terminal determinant, giving $T_b/p=|\det M|^{1/2}$ with $M=c_b1+b^{-1}Q_bD^{-1}Q_b^T$, the vacuum Pfaffian $p$ and terminal rank $r=12\cdot32^4$. The real part of $D^{-1}$ is the identity. Since $Q_bQ_b^T=1$, the least singular value of $M$ is at least $(1+b^{-1})/2$. The rank counts fine-spin components in each of the three real adjoint colors on the terminal torus. Complexifying to apply the charged Fourier transform preserves this dimension. [Physical Schur matrix](terminal_spectral_probability.md) · [Tilted Pfaffian orientation](fixed_resolution_saturation.md)

**Modes at the thermal zero.** For the distance $0<\rho\le1$ of the charged twist from zero, each of the two charged colors has exactly one Fourier momentum of norm $\rho/N$. Other charged momenta have distance at least $(2\pi-1)/N$, and neutral momenta have distance at least $\pi/N$. The normalized cell sum for each soft plane wave is the product of four one-dimensional geometric averages. Each has modulus between $2/\pi$ and one. The two image waves are orthogonal by color, and the block acts trivially on their spin coordinates. Hence the eight nonzero singular values of the compressed soft inverse are its eight fine singular values multiplied by the corresponding squared cell amplitudes and by $b^{-1}$. They lie between $c/\rho$ and $C/\rho$ because $N=32b$. The compressed complement is bounded uniformly, using the positive minimum of $4A/L$ in [the scalar determinant comparison](thermal_flat_determinants.md). The singular-value perturbation inequality controls the largest eight and bounds the ninth and subsequent singular values from above. The real-part estimate provides their lower bound. Multiplying all $r$ singular values to the power $1/2$ gives the factor $\rho^{-4}$, which cancels the $\rho^4$ of $p/p(1)$. Away from this zero all singular values of $b^{-1}D^{-1}$ are bounded. At the zero itself continuity of the undivided polynomial yields the same upper and strictly positive lower bounds.

For a direct normalization check take only the temporal holonomy detuning $\theta$. On the two charged coarse modes the complete covariance, including all their temporal aliases, has eight singular values $[((1+b^{-1})/2)^2+\cot^2(\theta/64)]^{1/2}$. The eight fine soft modes contribute $|\sin(\theta/(2N))|^4$ to $p$. Their exponents and blocking factors give

$$
\lim_{\theta\to0}\sin^4\!\left(\frac{\theta}{2N}\right)
 \left[\left(\frac{1+b^{-1}}2\right)^2+\cot^2\!\left(\frac{\theta}{64}\right)\right]^2
 =\left(\frac{32}{N}\right)^4=b^{-4}.
$$

The other fine and terminal modes remain in the full determinant formula. [Exact temporal compression](terminal_thermal_holonomy.md)

**Compact gauge integral.** The smooth amplitude $\prod w\,[T_b-R_N(\infty)p]$ vanishes at each center since all the center changes are invisible to adjoint links and their block transports. Equations (2)–(3) of the compact gauge calculation give precisely the stated angular residue after division by the central vacuum. Near a center the inverse has norm at most $CN$, the change of $D$ is bounded by $C|u|/N$ for the reduced twist $u$, and the change of $Q_b$ by $C|u|$. The resolvent identity with the external factor $b^{-1}$ makes $M$ Lipschitz uniformly in $N$. The terminal determinant then has Lipschitz constant bounded in terms of $r$. Thus its centered difference cancels one power of the angular density bound $C|u|^{-4}$. The four-dimensional radial integral converges. On the complement of the center patches the density is bounded and the preceding two-sided bounds control $T_b/p(1)$ including at resonance. I accept both equations and the period-uniform absolute bound on the coefficient in equation (2). The estimate on the interacting remainder at $g_N^2=K_0/\log N$ is open. [Compact normalization, equations (2)–(3)](../wilson_thermal_mass_root/README.md)

One can also cancel a second power at each center. In a unit angular direction use a real parameter $t$ and write primes for its derivatives. The flat spin symbols give $\|D'\|\le C/N$ and $\|D''\|\le C/N^2$. In the central patch $\|D^{-1}\|\le CN$, and

$$
(D^{-1})''=2D^{-1}D'D^{-1}D'D^{-1}-D^{-1}D''D^{-1}.
$$

After multiplication by $b^{-1}$ both inverse derivatives have bounded norm. The first and second derivatives of each transport in the tree average have norms at most $C b/N$ and $C(b/N)^2$ by its diagonal phase on flat links. Cauchy–Schwarz on disjoint cells gives the same bounds for the normalized average. Therefore $M$, its first two derivatives and $M^{-1}$ have uniformly bounded norms there. Twice differentiating $\log|\det M|$ gives $\operatorname{Re}\operatorname{Tr}(M^{-1}M''-M^{-1}M'M^{-1}M')$, bounded by $C_r$. Weyl conjugation takes the reduced twist $u$ to $-u$ and preserves the determinant, so its first angular derivative vanishes at the center. Taylor integration now bounds the centered $|\det M|^{1/2}$ by $C_r|u|^2$. Since $p/p(1)$ is bounded, the absolute angular integrand in equation (2) is bounded by $C_r|u|^{-2}$ in that patch.

Signed by OpenAI Codex, independent reviewer `thermal_scope`.
