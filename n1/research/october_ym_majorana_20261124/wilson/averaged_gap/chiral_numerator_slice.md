# The actual Ward numerator observes the chiral-even propagator

Take the positive bare endpoint $m=1/2592$, $M=\log(1+m)$, $3\mid N$, and the original symmetrized fixed-point numerator $K_P(u)$ at an integer lag $u$ with $4\le u\le N/2-2$. Let
$$
 A(u)=Z_N^{-2}\iint |K_P(u)|\,dW(U)dW(V)
$$
in the original two Wilson histories. Write $S=D_m^{-1}$, $E=(S+\gamma_5S\gamma_5)/2$, $O=(S-\gamma_5S\gamma_5)/2$, and let $1_j$ restrict to time slice $j$. For $r=u-1$ or $u+1$ put $h=c_2^B(r)>0$, the normalized magnetic selfcorrelation, and $n=N^3$. The positive physical vacuum expectation satisfies
$$
 \mathbb E\|1_r E 1_0^*\|_{\rm HS}
 \le \frac{C n^3(1+\beta)^{97}}{h}
       \left(1+\frac{C_m n e^{-Mr}}h\right) A(u).                     \tag{1}
$$
In particular at $\beta=4\log N/K_0$ for fixed $K_0>0$, if $r=N/3+o(N)$ then
$$
 A(u)\ge e^{-Mr-o(N)}\mathbb E\|1_r E 1_0^*\|_{\rm HS}.            \tag{2}
$$

**The scalar observed on the second history.** Write $r_B=c_1^B(r)/h$, so $|r_B|\le1$ by the folded magnetic Gram. On the first history select the twelve magnetic source leaves and the $3n$ magnetic sink faces at $r$. The integrated selected supercurrent is $Z_N(r-u)(h,c_1^B(r))/2$ and the mixing current vanishes. On the second history take any one source leaf in any plane $Q$ and one electric face at $r$. The two centered placements do not share a temporal plaquette. In the [original numerator with its symmetrization](physical_numerator_polarizations.md) the two centered factors and the symmetrization leave a common factor $1/8$. The scalar being tested on the second history is, up to the common sign, the first electric mass readout minus $r_B$ times the second. Across the two corners of the selected electric face the same color is transported along their spatial edge. For each spin block of $S$ its contraction is tested against
$$
 \operatorname{tr}[\Gamma_Q(I-r_B\gamma_0)\Gamma_{0i} S]
  =\operatorname{tr}[\Gamma_Q\Gamma_{0i} X],\qquad
 X=E+r_B\gamma_0 O .
$$
Indeed $\Gamma_{0i}$ anticommutes with $\gamma_0$, $\Gamma_Q\Gamma_{0i}$ commutes with $\gamma_5$, and the odd part of $(I+r_B\gamma_0)S$ has zero trace against this even word. The charge-conjugated source contributes its fixed barred-row sign in both traces. Each specified pair of source leaves and sink faces costs at most $C(1+\beta)^{30}$ in the double integral by the [six-link estimate](center_star_polynomial_cost.md). Performing the signed first-history integral, then bounding the absolute expectation on the second history by the sum of these unrestricted double absolute integrals, proves that each extracted second-history scalar in physical vacuum units has absolute expectation at most $C n(1+\beta)^{30} A(u)/h$.

**Recovering the even block.** The eight orthogonal even Clifford words all occur up to sign as $\Gamma_Q\Gamma_{0i}$ for at least two different $i$. Use the [two-direction square and the full four-leaf source color frame](spatial_sum_point_propagator.md) on the norm mark $\|\operatorname{Pf}(CD_m)X_{zx}\|_{\rm HS}$, where $x,z$ are fixed sites on the two slices. Since $r_B$ is a deterministic scalar, the marked tensor is a fixed linear combination of undivided cofactor entries and has the same per-link degree bound as the original cofactor. On at least half its own marked mass all three spatial squares have least singular value at least $c(1+\beta)^{-66}$ and all six source color frames have least singular value at least $c\beta^{-1/2}$. Each square recovers the tested coefficient at its corner $z$ with the other fifteen unknown field values present. The recovered eight words determine the entire even matrix $X$ for every pair of colors. Summing the fixed number of extracted scalar moduli and using the preceding bound therefore gives
$$
 F:=\max_{x\in0,\,z\in r}\mathbb E\|X_{zx}\|_{\rm HS}
 \le C n(1+\beta)^{97} A(u)/h .
$$
Here translation invariance makes $A(u)$ independent of the chosen point source $x$. The exponent covers $30+66+1/2$. This change of mark is applied before division by the physical partition.

**Removing the odd term.** In the magnetic self-source contraction use the propagator $X$ in the undifferentiated first readout at $r$, retaining both original magnetic clovers. The magnetic sink blade commutes with $\gamma_0$. Its contribution from $E$ gives exactly the first magnetic readout of $S$ and the one from $\gamma_0O$ gives exactly the second, because the untested parity has zero trace. Thus the integrated scalar is $c_1^B(r)+r_B c_2^B(r)=2r_B h$. Each clover is bounded on the compact link group, and the summed sink has $n$ terms. Consequently $2|r_B| h\le C n F$. [Exact noncommuting spin test](check_chiral_numerator.py)

For the original inverse decompose $D_m$ into its time-diagonal part minus its temporal hopping. The diagonal part has real part at least $1+m$. The hopping $P_-T_0+P_+T_0^*$ is unitary since the spin projectors are orthogonal and commute with the covariant shift. The Neumann expansion between the two slices starts at at least $r$ hops, giving $\|1_r S1_0^*\|\le e^{-Mr}/m$. This bounds each finite spin-color block of $O$ in Hilbert–Schmidt norm by $C_m e^{-Mr}$. Since $E=X-r_B\gamma_0O$, each $\mathbb E\|E_{zx}\|_{\rm HS}$ is at most $F[1+C_m n e^{-Mr}/h]$. The sum of the $n^2$ block norms dominates the whole-slice norm and proves (1). The [positive endpoint projected frequency theorem](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/positive_endpoint_frequency.md) gives $h=e^{-Mr+o(N)}$ on every sequence $r/N\to1/3$, yielding (2).
