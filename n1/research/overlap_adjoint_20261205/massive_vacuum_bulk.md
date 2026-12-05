# The extensive hard Dirac contribution to the physical mass comparison

Issue #305, adjoint overlap, C14/C18. Li Botao (operator), OpenAI Codex (derivation). Input main 3558c737e042b73a5a8724b2c0794e6b6f4510d7. Use the original thermal $N^4$ lattice, $N\ge3$ even, with $n=12N^4$ fermion coordinates. Write $s$ for an eigenvalue of $D^*D$ counted with complex multiplicity, where $D$ is the donor half-normalized overlap. The [mass polynomial](spectral_mass.md) uses $D_m=D+m(1-D)$. With $Z_m$ its original gauge-integrated Pfaffian, at every finite inverse coupling on the collar,
$$
 Z_{m_2}\ \ge\ \exp\!\left[\frac{3N^4}{256}(m_2^2-m_1^2)\right]Z_{m_1},
 \qquad 0\le m_1\le m_2\le1.                                         \tag{1}
$$
Already the squared singular values $1/256\le s\le255/256$ pay this entire lower bound. In particular $Z_{M/N}/Z_0\ge\exp(3M^2N^2/256)$ for $0<M\le N$. This tests the normalization cost of using a full massive vacuum as a majorant for the massless insertions.

### A bulk band on every admitted field

Write $A=H_0$ for the [November Wilson kernel, lines 37–48 and 199–203](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Operator/Gap.lean). Its polar decomposition $A=V S$ has $S=(A^*A)^{1/2}\ge1/\sqrt2$ by the [admitted adjoint plaquette bound](gauge_weight.md), and $D=(1+V)/2$ by the [donor definition](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Lattice/Overlap.lean#L52-L63). In each of the four directions the two hops in the Wilson expression act by $T_\mu$ and $T_\mu^*$ on complementary eigenspaces of the Hermitian spin matrix $\gamma_\mu$. Their sum with its common hopping sign has norm one. The diagonal term is $3$, hence $\|S\|\le7$.

Set $J=(A-A^*)/2$. With the original covariant shifts and thermal seam,
$$
 J=\frac12\sum_{\substack{\mu=1,\ldots,4\\\mathrm{lattice\ directions}}}
        \gamma_\mu(T_\mu-T_\mu^*),\qquad
 \|J\|_{\rm HS}^2=2n.                                                  \tag{2}
$$
Here $\|J\|_{\rm HS}^2=\operatorname{Tr}(J^*J)$. Different directions have zero spin trace. In a single direction the two-step shift has zero site trace because $N>2$, so each of the four diagonal terms contributes $n/2$.

For distinct directions the commutator of either orientation of their shifts has norm at most the adjoint plaquette chord $1/60$. This follows by multiplying the commutator by unitaries to obtain identity minus the oriented plaquette, including across the seam. In $[\operatorname{Re}A,J]$ the same-direction commutators vanish. Each of twelve ordered distinct-direction pairs costs at most $1/60$ by expanding the two half-sums. Therefore $\|AA^*-A^*A\|\le 2\cdot12/60=2/5$. Put $X=(AA^*)^{1/2}=VSV^*$. The identity
$$
 X-S=\int_0^\infty e^{-uX}(X^2-S^2)e^{-uS}\,du
$$
follows by differentiating $e^{-uX}(X-S)e^{-uS}$ and using the common positive gap. It gives $\|X-S\|\le\sqrt2/5$, also a bound for $\|V^*S-SV^*\|$. From $A-A^*=(V-V^*)S+V^*S-SV^*$ and (2),
$$
 \frac{\|V-V^*\|_{\rm HS}}{\sqrt n}\ge\frac{2\sqrt2-\sqrt2/5}{7}
 =\frac{9\sqrt2}{35},\qquad
 \frac1n\sum_{\substack{s\in\mathrm{spec}(D^*D)\\\mathrm{with\ multiplicity}}}
 s(1-s)=\frac{\|V-V^*\|_{\rm HS}^2}{16n}\ge\frac{81}{9800}>\frac1{128}.
$$
The equality follows from $s=(1+\cos\varphi)/2$ for each eigenphase $\varphi$ of $V$. Outside the claimed band $s(1-s)\le1/256$. Thus the band alone contributes at least $n/256$ to the sum. Since each summand is at most $1/4$, it contains at least $n/64$ singular values counted with multiplicity.

### Original gauge integral

For $m>0$ the field Pfaffian is strictly positive. The spectral mass formula gives
$$
 \frac{\partial}{\partial(m^2)}\log\operatorname{Pf}(CD_m)
 =\frac14\sum_{\substack{s\in\mathrm{spec}(D^*D)\\\mathrm{with\ multiplicity}}}
       \frac{1-s}{s+m^2(1-s)}.
$$
Every term is nonnegative. For $m\le1$ the band terms are at least $s(1-s)$ before the factor $1/4$. Their total derivative is at least $n/1024=3N^4/256$. Integration in $m^2$, continuity of the Pfaffian down to $m=0$, and integration with the unchanged positive gauge weight prove (1) on the full Ward family. Zero vacuum sectors at $m=0$ require no division. At the terminal scale $N=32b$, using $m=1/b$ costs at least $\exp(12N^2)$ in this uncorrected vacuum comparison. This lower bound concerns the two partition integrals; physical normalized source readings still require their own estimates.
