# The heavy Pfaffian sign from one space along the mass interval

Wilson–Majorana B08/C14, [Issue 107][issue]. Li Botao, human operator. OpenAI Codex. Input [d35b2785][input]. The [November QCD source shear][qcd] retains the source border of an invertible eliminated block. On the original adjoint thermal lattice we construct that block on **one field-dependent space for all masses** from $-1/2$ to $+1/2592$. This extends the [signed winding formula on the narrow cap][phase]. The two projections used below refine the [kinetic box lift][lift] and the [local heavy Wilson square][square].

## A common projection

Write $V=N^4$ for the number of sites, $3\mid N$, $N\ge36$, and $W=\operatorname{Re}D_0$ for the covariant Wilson half-Laplacian. Partition each circle into intervals with lengths between $l$ and $2l$, $1\le l\le N/2$. In each product box $Q$ drop all external bonds from the kinetic form and call the resulting Neumann operator $W_Q$. Use its full spin and adjoint color space. There is an absolute bound on the rank of its spectral projection below $l^{-2}$:
$$
 \operatorname{rank}\mathbf1_{[0,l^{-2})}(W_Q)
 \le e\operatorname{Tr}e^{-l^2 W_Q}
 \le 12e\left(\sum_{\substack{j\ge0\\\mathrm{Neumann\ modes}}}e^{-j^2/2}\right)^4.             \tag{1}
$$
In the expansion $e^{-4l^2}\exp[l^2(4I-W_Q)]$ the holding entries are nonnegative and every hopping entry is a positive weight times a unitary parallel transport. Each closed path contributes at most twelve times its scalar weight in trace. On an interval of length $s\le2l$ the scalar eigenvalues $1-\cos(\pi j/s)$ exceed or equal $2j^2/s^2$ for $0\le j<s$. The four scalar heat traces multiply, giving (1), also across a thermal sign.

Put $d_0=1/(2l^2)$. At site $x$ let $\epsilon_{\rm loc}(x)$ be the largest adjoint plaquette chord within distance six, as in the [heavy square estimate][square]. Mark $x$ if $30\epsilon_{\rm loc}(x)>d_0/8$. In each box take the orthogonal projection onto the **span** of the low Neumann space and all components of its marked sites. Their direct sum $P$ is real and spin scalar and commutes with $C$ and $\gamma_5$. It obeys
$$
 W+P\succeq 2d_0 I,\qquad
 30\epsilon_{\rm loc}\preceq (d_0/8)I+60P,\qquad
 \operatorname{rank}P\le C(V/l^4+l^4 E).                                  \tag{2}
$$
Here $E$ is the sum of the original fundamental plaquette defects $1-\operatorname{tr}U_p/2$. For the first inequality sum the nonnegative discarded bond forms and use $P\succeq\mathbf1_{[0,l^{-2})}(W_Q)$ in each box. For the second, the chord is at most two and $P$ dominates the marked-site projection. Each marked site forces an elementary defect exceeding $c l^{-4}$, since the squared adjoint chord is at most eight times the fundamental defect. Each plaquette serves boundedly many sites. Together with (1) this proves the rank bound. Only the sites have been counted by curvature; the low Neumann space is present even on flat fields.

## Singular floor and orientation

Let $H_m=\gamma_5D_m$ and $G=H_m-zI+iP$, $|z|\le d_0/4$. For a unit vector $v$ write $s=\|Gv\|$. The imaginary form gives $\|Pv\|^2=\langle P\rangle_v\le s$. Taking the real part after multiplying by $\gamma_5$ gives $|\langle W\rangle_v+m|\le |z|+s$, because $i\gamma_5P$ is skew-Hermitian. For $m\ge-d_0$, (2) gives $2d_0\le d_0+|z|+2s$, hence $s\ge3d_0/8$.

For $d=-m\in[d_0,1/2]$, the [Wilson commutator estimate][square] gives $H_m^2\succeq d^2 I+2(1-d)W-30\epsilon_{\rm loc}$. If $s\le1$, then $\|H_mv\|^2\le2z^2+8s$. Combining these inequalities gives
$$
 70s\ge d^2-2z^2+2(1-d)(d-|z|)-d_0/8\ge5d/8.
$$
For $s>1$ the desired bound holds directly. Thus $G$ has singular floor $g=d_0/112$ on the whole interval. At $z=0$ it has the stronger mass-dependent floor
$$
 \sigma_{\min}(G)\ge \max(d_0,|m|)/112 .                                  \tag{3}
$$
For positive mass the last improvement uses $\langle W\rangle_v\ge0$ in the real-part bound. Projection $P$ acts within boxes of graph diameter at most $8l$. Conjugation by an exponential of graph distance of slope $\alpha$ perturbs it by at most $2(e^{8l\alpha}-1)$, after subtracting the minimum distance in each box. The eight Wilson hops cost at most $8(e^\alpha-1)$. Taking $\alpha=\log(1+g/20)/(8l)$ gives off-diagonal inverse norm at most $2g^{-1}e^{-\alpha R}$ between sets at distance $R$.

Choose an isometric inclusion $J$ of the range of $P$, so $P=JJ^\dagger$. Throughout the mass path use the same $J$ on each fixed history. As in the [oriented phase proof, (4)–(5)][phase], $U(m,0)=I-2iJ^\dagger G^{-1}J$ is unitary and $-1$ is an eigenvalue precisely at a physical zero. Away from endpoint zeros the original Pfaffian sign, starting at the positive mass $+1/2592$, is
$$
 \exp\!\left(\frac{i}{4}
 \left[\operatorname{Tr}\operatorname{Arg}U_M-\operatorname{Tr}\operatorname{Arg}U_0-
 \sum_{\substack{0\le j<M\\\mathrm{mass\ steps}}}\operatorname{Tr}\operatorname{Arg}(U_j^\dagger U_{j+1})\right]\right),       \tag{4}
$$
where $U_j$ is the reduced unitary at the $j$th mass and Arg takes the principal eigenphases. The bound $\|\partial_m U\|\le2/\sigma_{\min}(G)$ follows from the inverse identity in the cited proof. Partition $|m|\ge d_0$ into intervals $[2^j d_0,2^{j+1} d_0]$ on each sign, truncated at the two specified endpoints. Divide each into 448 equal subintervals, and the central interval into at most 896 subintervals of length at most $d_0/448$. Equation (3) makes the change in $U$ at most $1/2$ on each subinterval. The number of distinct mass evaluations in (4) is at most $C[1+\log(1/d_0)]$. The physical matrix may be singular inside the mesh. At a singular endpoint the vacuum is zero and its full undivided source borders still follow from [the Schur identity (4)](heavy_patch_reduction.md) applied with this $P$. At each mass, forming the reduced matrix requires solving the regular full-lattice system with up to $\operatorname{rank}P$ right-hand sides.

At a specified field with $0<E<V$ one can choose
$$
 l=\max(1,\min(\lfloor N/2\rfloor,\lfloor(V/E)^{1/8}\rfloor)).
$$
Then (2) gives $\operatorname{rank}P\le C(1+\sqrt{VE})$. When the size cap applies, $V/l^4$ is bounded and $El^4$ is bounded as well. At $E=0$ take the maximal size. For $E\ge V$ the total dimension $12V$ suffices. This choice depends on the whole gauge field and stays fixed in mass. Its worst-case mesh uses at most $C(1+\log N)$ distinct mass values.

## Size in the original signed partition units

At stiffness $\beta=4\log N$, first take $l=\max(1,\lfloor\beta^{1/8}\rfloor)$. For every $a>0$ some $K_a$ gives, uniformly for $-1/2\le m\le1/2592$,
$$
 Z_m^{-1}\int e^{-\beta E}\,|\text{orthonormal source cofactor}|
 \;\mathbf1_{\operatorname{rank}P>K_a V\beta^{-1/2}}\,dU \le e^{-aV}.                \tag{5}
$$
Indeed (2) forces $E>cK_a V/\beta$ after an absolute initial threshold in $K_a$. Use $e^{-\beta E/2}$ to pay this cost. The original signed partition satisfies $Z_m\ge 2^{-6V} Z_{\rm g}(\beta)$ by [mass normalization][floor]. The cofactor is bounded by $(8+1/2592)^{6V}$ by complementary compression. The [pure stiffness comparison][pure] bounds $Z_{\rm g}(\beta/2)/Z_{\rm g}(\beta)$ by $e^{CV}$. Increasing $K_a$ proves (5), including any finite initial periods. An unrestricted second history with an orthonormal cofactor costs at most $[2(8+1/2592)]^{6V}$ in its own signed units and can be absorbed in (5). The exceptional event and the retained space are common to every mass. Here $g\ge c\beta^{-1/4}$ and the sign needs at most $C(1+\log\beta)$ reduced mass evaluations.

On the original cap $|m|\le1/2592$ one can instead choose $l=\max(1,\lfloor\beta^{3/20}\rfloor)$. Let $H_r$ denote the product of singular values clipped below $r=\beta^{-1/20}$, once per Majorana pair, as in [the signed pressure comparison][phase]. For every $B>0$ there is $K_B$ such that, for all sufficiently large admitted periods,
$$
 Z_m^{-1}\int e^{-\beta E}H_r\,
 \mathbf1_{\operatorname{rank}P>K_B V\beta^{-3/5}}\,dU
 \le e^{-B V\beta^{-1/5}},\qquad
 g\ge c\beta^{-3/10}.                                                       \tag{6}
$$
The deterministic box contribution in (1) is at most $CV\beta^{-3/5}$. The remaining rank forces at least $c(K_B-C)V\beta^{-3/5}$ distinct bad plaquettes. At least half involve one common axis. Each has fundamental defect at least $c\beta^{-3/5}$. The [clipped comparison leading to (3)][phase] costs $e^{CV\beta^{-1/5}}$ relative to the pure measure at $b=\beta-C\beta^{4/5}\ge\beta/2$. For $h$ prescribed faces involving that axis the pure temporal exponential moment at coefficient $b/2$ is at most $2^{3h/2}$. The union over choices costs at most $4{3V\choose h}$; use $h$ equal to the integer part of a fixed multiple of $(K_B-C)V\beta^{-3/5}$. Its log entropy per face is at most $C_{K_B}\log\beta$, whereas each selected face costs at least $c\beta^{2/5}$. The resulting exponential absorbs both the pressure cost and the prescribed $B$. Fixed-degree undivided source insertions cost at most one factor $r^{-1}$ per omitted pair times their exterior Gram volumes. Polynomially many translates and an independent second history obey the same bound after increasing $K_B$. Equations (4)–(6) locate the remaining signed Ward comparison on a smaller space. Its integrated sign remains open.

[Exact constants, mass meshes and a noncommuting box-projection fixture](check_heavy_mass_orientation.py). Independent internal OpenAI Codex reviewer `scope_review` checked (1)–(6), the fieldwise optimization and the count of mass evaluations.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/d35b2785cc75b1fa5b27a264af78f77a4fd76791
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/QCD/Grass/Schur.lean#L57-L78
[lift]: ../../stage45_wilson_defect_modes_20261128/defect_island_elimination.md
[square]: WILSON_HEAVY_PLAQUETTE_GAP_AND_DEFECT_RANK.md
[phase]: anchored_wilson_majorana_phase.md
[floor]: ../../november_majorana_transfer_20261201/donor_pressure_source_audit.md
[pure]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e06f7e5fc21501a25af30fe8ba3a90ac63f25271/n1/research/october_ym_majorana_20261124/wilson/signed_window/pure_su2_pressure_ratio.md
