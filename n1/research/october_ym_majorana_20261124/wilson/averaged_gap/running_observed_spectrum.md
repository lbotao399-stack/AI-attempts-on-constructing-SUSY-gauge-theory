# Running-mass Schur spectrum with all temporal products prescribed

Issues 112 and 149, Wilson–Majorana B08, task 27. Li Botao, human operator. OpenAI Codex, calculation following 42fe0d5. Use both original ratio-three steps of fine side $N=9n$, cubic thermal boundary conditions, fixed patches and their good-cell hypotheses. Set $\beta=4\log N/K$ and first noise stiffness $z_1=b\beta$ with fixed $K,b>0$. Prescribe every final temporal product at arbitrary values $T$ and integrate the individual final links at those products. Two different Majorana weights give the following estimates.

**Sampled joint matrix.** Use the absolute Pfaffian of the original joint fine and intermediate Majorana matrix $\mathcal L$, or any of its nonzero raw complementary comasses as in the [source estimate](logarithmic_joint_sources.md). Let $m$ be the bare mass in the original small cap and $\delta=\max(0,-m)$. For each fixed $C>0$ and $0\le z_2\le C\beta n$, the fraction of singular values of the sampled second Schur matrix $L_2$ at most $u$, averaged under this observed positive law, is at most
$$
 \exp[-c\beta\min((u+\delta)^{-2},N^4)]                               \tag{1}
$$
for sufficiently large $N$ and sufficiently small $u+\delta>0$. The same bound holds for the fraction of Hermitian-part eigenvalues at most $u$ ($u>0$). Constants may depend on $C,b,K$ and the patch, uniformly in $T$. At the running mass $m=-12/(25\beta)$ there are $c_0,c_1>0$ such that
$$
 \Pr_{\lvert\operatorname{Pf}\mathcal L\rvert,T}
       (\operatorname{Pf}_{\rm norm}\mathcal L<0)
       \le \exp(-c_1\beta^3),\qquad
 \Pr_{\lvert\operatorname{Pf}\mathcal L\rvert,T}
       (\lambda_{\min}(\operatorname{Re}L_2)\le c_0)
       \le N^{-10}
 \tag{2}
$$
eventually. The orientation in (2) uses the original charge normalization. These are statements about the sampled matrices on both levels.

Take a rectangular block with sides $R$ to $2R$ in final-cell units and expose the exterior variables of the [unobserved block comparison](logarithmic_joint_sign.md). Its variable fine and intermediate links, including every affected first-site or bond tag, lie within a fixed enlargement. Realize the second tags by fresh fixed uniforms; hence every prediction depends on its intermediate patch and connector inputs alone. Only $O(R^3)$ final temporal cycles meet the transverse projection of these enlarged patches. The other cycle factors of the likelihood depend only on the exterior. Each affected factor ranges between the minimum and maximum of $K_{z_2}^{*n}$. The [exact bridge inequality, (2)](observed_temporal_holonomies.md) bounds the log of their ratio by $\pi^2z_2/(2n)$, including every predicted and prescribed product. Thus the observed conditional numerator-to-denominator bound for a majority-bad block costs at most
$$
 \exp(C_J R^3 z_2/n)\exp(-c_b\beta R^4).
$$
Indeed the unaffected likelihood factors cancel and the extrema on the remaining factors bound the two positive integrals before doing the original cap interpolation. The fixed second uniforms can be integrated afterward. For $z_2\le C\beta n$ choose $R_0$ large enough to absorb the extra surface term for every $R\ge R_0$. The [rectangular count and massless floor](logarithmic_joint_tail.md) now prove (1) with the same choice of $R$ of order $\min((\delta+u)^{-1/2},N)$. No translation invariance of $T$ is needed to sum the individual block probabilities.

On a block with a strict majority of good cells the sampled massless joint form dominates $a_0/R^2$ times its joint norm, where $a_0=365991/1152823688$. At $m=-12/(25\beta)$ take $R=\lfloor\sqrt{25a_0\beta/48}\rfloor$ for the sign. When all blocks pass the test the whole massive joint form is strictly accretive. The normalized real Pfaffian is positive by the accretive homotopy to the identity with the same charge. A union bound costs at most $n^4$ and leaves $\exp(-c_1\beta^3)$. For the second assertion of (2), fix a sufficiently large $R$ with $4c_b'R^4/K>15$, using the reduced probability exponent $c_b'$. Eventually $\delta<a_0/(2R^2)$ and the global Schur substitution gives the asserted probability with $c_0=a_0/(3R^2)$. The constant $c_0$ is not a $1/72$ estimate.

**Original bare absolute-Pfaffian sampling, threshold $1/72$.** Instead insert only the absolute original fine Wilson–Majorana Pfaffian at any sampling mass in $[-1/2592,1/2592]$, followed by the actual two gauge transitions. For every test mass in $[-1/2592,0]$ let $f$ be either low-mode fraction of the sampled $L_2$ at threshold $1/72$. Uniformly in $T$ and in these masses,
$$
 \mathbb E_T f\ \le\ C_{b,J}
 \left[\frac{1+\log\beta}{\beta}
       +\frac{1+z_1+\log(1+z_2)}{\beta n}\right] .                    \tag{3}
$$
The same bound up to a fixed factor holds for the expected low-mode fraction of the Hermitian part of the conditional mean $\mathbb E[L_2\mid U,T]$. In particular the two fractions tend to zero in probability whenever $\log(1+z_2)=o(\beta n)$, for every fixed $K,b>0$ and at the original running sampling masses $\pm12/(25\beta)$ eventually.

Write $V_0=N^4$, $V_1=(N/3)^4$, and let $E$ denote the total fine Wilson price and $B$ the sum of the $4V_1$ first-bond prices relative to their actual tagged predictors. Use product Haar on fine and intermediate links, the original conditional first tag law and the independent second tag uniforms as a normalized prior. The unnormalized observed weight is $e^{-\beta E-z_1B}$ times the absolute bare Pfaffian and the product of translated final cycle densities. By the [dense sheet construction](dense_cycle_seam.md), integrating over the normalized first transition gives observation density at least $e^{-C_J(1+z_1)n^3}$ for *every* $U$. Each cycle density is bounded above by $C(1+z_2)^{3/2}$. The first Haar noise normalization contributes at worst $C V_1[1+\log(1+z_1)]$ to the negative logarithm of the partition.

The unobserved bare fine partition has lower bound $\exp[-C V_0(1+\log\beta)]$ and the absolute bare Pfaffian is at most $13^{6V_0}$ in charge units. These follow from the [one-link polynomial interpolation on the fine identity caps](absolute_joint_mean.md). For odd temporal side $N$, at antiperiodic momentum $\pi$ the Wilson real part is at least $2+m\ge1$. At the remaining temporal momenta the product of the $|\sin p_0|$ is $N/2^{N-1}$, since their doubled phases are exactly the nonidentity $N$th roots of unity. Thus the same free lower bound $2^{-6V_0}$ used in the interpolation holds also on odd sides.

Nonnegative relative entropy of the observed probability against its normalized prior now gives
$$
 \beta\mathbb E_T E+z_1\mathbb E_T B
 \le C_b V_0(1+\log\beta)+C_J n^3[1+z_1+\log(1+z_2)] .                \tag{4}
$$
In the [sampled good-cell test](rare_centers.md), each bad cell has a failed fine face of price at least $\epsilon^2/8$ or an intermediate bond of price at least $\eta^2/2$, for its two fixed tolerances. Each fine face enters a bounded number of enclosing patches and intermediate test bonds are disjoint between cells. Thus the bad-cell fraction is at most $C_J(E+B)/n^4$. On each sampled history either low count at $1/72$ is bounded by 972 times the number of bad cells, out of $972n^4$ intermediate components. This proves (3). For any fixed positive threshold on that fraction, dropping $e^{-\beta E-z_1B}$ from the restricted integral after charging its failure cost gives an upper tail $\exp(-c\beta n^4)$ eventually in the same limiting regime.

For the conditional mean, let $p_C(U,T)$ denote the conditional bad probability on cell $C$. The good form dominates $c_g\|y_C\|^2$, $c_g=121997/4104000>1/72$. The universal cell comparison after dropping the Gram is $-3\|y_C\|^2/2591$. Before Schur substitution, conditional averaging therefore gives the block floor $c_g-(c_g+3/2591)p_C$. The first physical lift depends only on $U$. Min–max bounds the conditional low fraction by $(c_g+3/2591)/(c_g-1/72)$ times the conditional expected bad fraction. Integration gives (3). Both (1) and (3) preserve the original Dirac boundary conditions. The joint sign in (2), the bare absolute sampling in (3), and the signed physical two-source Ward numerator have different measures.
