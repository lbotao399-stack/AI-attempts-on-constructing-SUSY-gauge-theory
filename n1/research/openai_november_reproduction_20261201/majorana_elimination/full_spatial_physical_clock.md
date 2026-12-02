# Physical-time propagation of the full spatial Ward plane

Use the [unfiltered comparison, equation (3)](full_spatial_ward_mass.md), with $\beta=4\log N$, $3\mid N$ and $0<b<77/100$. Write $t=N/3$ and let $c_2,c_1$ be the original temporal-gamma and scalar mass-spinor traces. For any $m=m_N\to0$ with $m\ge-b/\beta$, put $\Gamma=\beta^{-1/32}+\max(m,0)$. At the original physical clock,
$$
 \frac{c_2(t)\pm c_1(t)}{2g^2}\ge c\,\Gamma^4 e^{-CN\Gamma},
 \qquad
 \frac{|\partial_0^c c_1(t)|+|\partial_0^c c_2(t)|}{c_2(t)}
           \le C\Gamma .                                               \tag{1}
$$
Constants may depend on $b$. For $-b/\beta\le m\le C_0/\beta$ with $C_0$ fixed, take $R=2\lfloor c_*\beta^{1/64}/2\rfloor$ for a sufficiently small fixed $c_*>0$. At the same physical clock the original positive two-plane Wronskian $\mathcal W(t)$ of [the centered spin identity][w] satisfies
$$
 \lambda_{\min}\mathcal W(t)\ \ge\
             c g^4 R^{-17}\exp[-64(t-R)/R].                            \tag{2}
$$
The factors on the right refer to the original signed vacuum. The [previous Wronskian bound][w] supplies a subexponential rate with cutoff thresholds depending on the chosen energy bands. Here the time and energy scales are explicit.

## Full mass-spinor projections

Let $p_\sigma=(c_2+\sigma c_1)/2$ for $\sigma=\pm1$ and put $l=\lfloor c/\Gamma\rfloor$. At each of $l,2l$ the unfiltered infinite-volume free $p_\sigma/g^2$ is between fixed positive multiples of $l^{-4}$. To see the lower bound restrict the spatial momentum integral to $1\le l|\boldsymbol k|\le2$. At zero mass the full two-plane trace on this shell has positive leading coefficient in both projected spins. For a nonnegative comparison mass with $ml\le c$, the small-momentum photon and Wilson poles on this compact shell are continuous in $ml$, including at zero. The sum over the transverse polarizations stays uniformly positive for sufficiently small $c$. For the upper bound the photon curl residue costs $C|\boldsymbol k|$, each normalized Wilson residue is bounded, and the combined energy is at least $c'|\boldsymbol k|$. Integration gives the two stated powers. On the negative side the comparison uses the massless column. Decreasing $c$ absorbs the absolute $C_b\beta^{-1/8}$ error at both lags since $l^4\beta^{-1/8}\le c^4$.

Each original projected norm is a positive sum of temporal transfer exponentials; its logarithm is convex on disjoint lags. The secant from $l$ to $2l$ thus bounds all subsequent unit log slopes below by $-C/l$. This gives $p_\sigma(t)/g^2\ge c l^{-4}\exp[-C(t-2l)/l]$, and the same lower within two steps of $t$. The thermal bounds at $2N/3$ give $p_\sigma(2N/3)/g^2\le C$. The secant from $t+1$ to $2N/3$ bounds the earlier slopes above by $C/l+C\log(l)/N\le C'/l$. Consequently $|\partial_0^c p_\sigma(t)|\le C p_\sigma(t)/l$. Summing the two projections proves (1).

## Oppositely oriented bands in the physical Wronskian

Keep the orthonormal source directions $(E+B)/\sqrt2,(E-B)/\sqrt2$ of the [free Wilson calculation][residue]. In this basis dilate the second source by $R^2$. If $D_R=\operatorname{diag}(1,R^2)$ and $G_\sigma$ is the actual unfiltered plane matrix, then for $s=1/2,1,8$ its comparison matrix $R^4D_R(G_\sigma^{\rm free}(sR)/g^2)D_R$ converges to the following positive matrix times a common positive normalization from the first source:
$$
 A(s)=
 \begin{pmatrix}
 s^{-4} & s^{-6}/2\\
 s^{-6}/2 & 35s^{-8}/64
 \end{pmatrix},
 \qquad \det A(1)=19/64 .
$$
All masses in (2) admit the massless comparison. The exact fractions are the angular and radial moments in [the original two-plane residue, equation (3)][residue]. On the original measure the scaled matrix error at each clock is at most $C R^8\beta^{-1/8}\le Cc_*^8$ by the entry estimate. Direct rational determinants give the strict form inequalities $A(8)\prec A(1)/16$ and $A(1/2)\prec1024 A(1)$. Taking $c_*$ small preserves both strict margins, as well as a fixed positive lower for the scaled matrix at $R$. Undoing the dilation gives
$$
 G_\sigma(R)\succeq c g^2 R^{-8}I,\quad
 G_\sigma(8R)\preceq G_\sigma(R)/16,\quad
 G_\sigma(R/2)\preceq1024 G_\sigma(R).
$$

The positive transition measure of each projected matrix at $R$ acquires weight $e^{-(t'-R)E}$ at lag $t'$, where $E$ is its signed transfer energy. Its part with $E<1/(8R)$ is bounded by $e^{7/8}G_\sigma(8R)$, including all negative energies. The part with $E>32/R$ is bounded by $e^{-16}G_\sigma(R/2)$. Since $e^{7/8}/16+1024e^{-16}<1/2$, the original forward band $[1/(8R),32/R]$ carries at least $G_\sigma(R)/2$ in **each** spin. At $t=N/3$ each contributes at least $c g^2R^{-8}\exp[-32(t-R)/R]I$.

In the [positive unequal-energy representation of $\mathcal W$][w] restrict the first spin to this positive band and the coherent reversed spin to its negative. The midpoint weights at different energies acquire the factor $2(\sinh E_i-\sinh E_j)\sinh[(N/2-t)(E_i-E_j)]$. Relative to the product of the two forward weights at $t$, this is at least
$$
 2\sinh[1/(8R)]\{1-\exp[-4(N/2-t)/(8R)]\}\ \ge\ c/R .
$$
The two restricted matrices have the lower bounds just proved. Their tensor product proves (2) and retains the original electric–magnetic mixed entries. The physical Ward numerator additionally depends on the signed electric fractions in these transitions. Its sign at the fixed negative endpoint is open.

Li Botao, human operator. OpenAI Codex, Wilson–Majorana B08, Issue 107. Distinct OpenAI Codex AI review by transfer_review of the signed spin propagation, free shell lower bound, thermal secants, both original shrinking bands and Wronskian normalization. [Exact matrix and power replay](check_full_spatial_ward_mass.py)

[w]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/physical_ward_secants.md
[residue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/subpole_microscopic_residue.md
