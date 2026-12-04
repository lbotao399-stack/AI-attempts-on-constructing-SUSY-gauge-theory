# Retained modes at the fixed negative Ward endpoint

Use the [smooth Schur factorization][split] on the actual signed Wilson–Majorana family, now at the fixed lower endpoint $m=-a=-1/2592$, $\beta=4\log N$, $3\mid N$. In either independent history of the full fixed-origin Ward numerator, condition on its two-history integrand having either sign and use its absolute value times the original Wilson weights as density. Normalize each sign separately. With $V=N^4$, the following limits hold in mean and probability for both signs:
$$
 \frac{\operatorname{rank} S}{12V}\longrightarrow \frac1{50^4},
 \qquad
 \frac{\#\{\sigma(R)<1/5\}}{12V}\longrightarrow 0 .
$$
Here $S$ is the box lift in the factorization, $R=I-SM^{-1}S$ its retained matrix, and singular values count individual spin-color dimensions. The first count measures the auxiliary variables entering the shifted sources. The second measures potentially ill-conditioned directions of their quadratic form.

Take $N\ge2500$ and divide each axis into $\lfloor N/50\rfloor$ intervals of lengths 50 and 51 by distributing the remainder. A box with sufficiently small sum $E_{\rm box}$ of internal fundamental plaquette deficits has exactly three color eigenvalues below $2a$ and all others above $3a$. Indeed the flat Neumann eigenvalue above the three-dimensional kernel is at least
$$
 1-\cos(\pi/51)>\tfrac12(3/51)^2-\tfrac1{24}(3/51)^4>7a/2 .
$$
Use a coordinate-ordered tree from one corner. A bond in this frame is a product of at most $204$ parallel transports of internal plaquettes or their inverses. Move its last coordinate step through the later portions of the tree path, one square at a time. The original quaternion chord of each plaquette is at most $\sqrt{2E_{\rm box}}$ and its adjoint operator chord at most twice that. The eight directed off-diagonal half-hops give
$$
 \|W_{\rm box}|_{\rm one\ box}-W_{\rm free,box}\|
 \le 8\cdot204\sqrt{2E_{\rm box}} .
$$
Both operators are compared in this tree frame; Neumann diagonals agree. Thus $E_{\rm box}<a^2/(512\cdot204^2)$ gives perturbation less than $a/2$. Eigenvalue min–max and the plateau of $f$ give rank exactly twelve with spin. The exceptional boxes have disjoint internal faces. Each contributes at most $12\cdot51^4$ to the absolute difference from twelve. Deterministically,
$$
 \left|\operatorname{rank}S-12\lfloor N/50\rfloor^4\right|
 \le 12\cdot51^4\,(512\cdot204^2/a^2)E .
$$

For any auxiliary vector $v$, put $x=M^{-1}Sv$. Then $Dx=SRv$ and $v=Rv+Sx$. Requiring $x$ to be orthogonal to the right singular space of $D$ below $a/2$ imposes at most its dimension in linear constraints on $v$. On this preimage,
$$
 \|v\|\le\|Rv\|+\|S\|\,(2/a)\|Dx\|\le 5\|Rv\| .
$$
The variational characterization of singular values applies also at kernels. The [Wilson square bound][edge] puts at most $C(1+E)$ individual physical eigenvalues of $D^\dagger D$ below $m^2$, by discarding the negative spectral space of the kinetic operator minus the local curvature potential. Consequently
$$
 \#\{\sigma(R)<1/5\}\le \#\{\sigma(D)<a/2\}\le C(1+E).
$$

For the unrestricted fixed-origin two-history mark, the [pressure comparison at $\beta/2$ and $\beta$][pressure] gives probability at most $e^{(C-A/2)V}$ for the event $E>AV/\beta$ in a specified history under the absolute mark. For fixed origins its lower-pressure witness follows from the independently translated pair attaining at least the magnitude of the origin-averaged evaluation, as in that proof. The upper bound is unchanged. The [center comparison][odds] bounds the inverse of each sign's mass fraction by $1+3N^{112}+N^{-112}/12$. Multiplying the exceptional probability by this quantity proves both limits: take $A>2C+4$, then the exceptional probability is at most $e^{-V}$ eventually and the counts divided by $12V$ are bounded by one. Both estimates refer to the original Ward clocks and mass. They permit an extensive retained space even though the proportion below the stated singular threshold tends to zero. The relative masses of the two orientations still determine the sign of their difference.

[split]: smooth_box_ward.md
[edge]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7edf83203d21f2ba98f3566d86c5d56dca80c5e4/n1/research/openai_november_reproduction_20261201/majorana_elimination/wilson_spectral_edge_count.md#L27-L41
[pressure]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7edf83203d21f2ba98f3566d86c5d56dca80c5e4/n1/research/openai_november_reproduction_20261201/majorana_elimination/absolute_ward_contrast_pressure.md
[odds]: retained_ward_odds.md
