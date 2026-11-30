# The rectangular thermal limit and the odd ground-state spectral measure

Issue 149, fixed bare mass $m=-1/2592$. Let $T$ be the positive physical transfer on the periodic spatial $N^3$ torus, $n$ the temporal period, and $\beta=4\log N/K$ with fixed $K>0$. The estimates required to project onto the maximal eigenspace are uniform over $n\ge N$.

**Rectangles.** The pure relative-pressure proof cuts each of the four periods into intervals with lengths in $[b,2b]$, where $b=\lceil(\log\beta)^2\rceil$. Its inter-box count is at most $C nN^3/b$ on a rectangle. The within-box Gaussian errors are uniform on those sizes. For any fixed $u>0$ this gives, uniformly for $n\ge N$,
$$
 \frac{1}{nN^3}\log\frac{Z_{\rm g}(u\beta,u\beta)}{Z_{\rm g}(\beta,\beta)}
 =-\tfrac92\log u+o(1).
$$
If the temporal stiffness $b'$ lies in $[\beta/2,\beta]$, the moment of $\exp(\beta E_{\rm W}/4)$ in the pure anisotropic law is bounded by $Z_{\rm g}(\beta/4,\beta/4)/Z_{\rm g}(\beta,\beta)$ by monotonicity. Jensen and translations bound the mean defect of each individual plane by $C/\beta$. The estimate uses no permutation interchanging time and space. [Pure box calculation](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/pure_su2_pressure_ratio.md)

In the fixed-mass pressure comparison, tree rotations, occupation matrices, kinetic min–max and the trial singlet are one-slice estimates. Raising the comparisons to power $n$ multiplies their logarithmic costs by $n$. The spectator Fock character costs $6N^3\log2$ in the full logarithm, hence $6\log2/n$ after division. The preceding pure plaquette bound controls the ordered-tree chord penalty. With $F$ the one-slice Fock multiplier, the pressure comparison and the convex excitation inequality give
$$
 0\le N^{-3}\langle\log\|F\|-\log F\rangle_{T^n}
 \le C(\beta^{-1/15}+1/n).
$$
For the actual spatial gauge and electric marginals the explicit factor in the rectangular source is $1+(n^{-1}+(nN^3)^{-1})\log\beta$, bounded uniformly. Its electric bound gives $d/\beta\to0$ in probability and $\mathbb E[d\,\mathbf1_{d>c\beta}]=O_c(1)$ at every $c>0$ for the link representation dimension $d$. The clipping proof uses a $1/n$ power of the restricted partition and bounds each multiplicity after taking that root by its full multiplicity. Its positive-part recurrence therefore gives $\mathbb E[(d/\beta)^p\mathbf1_{d>c\beta}]=o(1)$ at every fixed integer $p\ge1$, uniformly over $n\ge N$. [Fixed-mass frame and excitation comparison](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/fixed_negative_mass_pressure.md) · [Rectangular electric estimate](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/physical_running_pressure.md) · [Component clipping, (2)–(4)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/signed_electric_casimir_tail.md)

A fixed canonical word involves finite row approximations on the spatial torus. The excitation bound, convergence of bounded spatial words in a rooted frame, and the flat one-particle gap characterize the limiting quasi-free vacuum. The finite-shift electric commutator errors in moving a fixed word through $h$ time steps tend to zero uniformly by the preceding moment bound. The exterior empty interval has length $n-h\ge n/2$ eventually and the Schatten exponents in the trace proof use its actual period $n$. These bounds apply along every sequence $n(N)\ge N$. This proves uniformity by the subsequence criterion and includes words in canonical creation and annihilation operators. [Equal-time canonical argument](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/signed_slice_gluino_hierarchy.md) · [Fixed-gap commutations](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/signed_multitime_gluino_singlets.md)

**Ground projection.** At a specified spatial site and one canonical spin, let $c_1,c_2,c_3$ be the three annihilators in the adjoint colors and $O=i(c_1+c_1^*)(c_2+c_2^*)(c_3+c_3^*)$. The canonical anticommutators give $O^*=O$ and $O^2=I$. Adjoint rotations have determinant one, so $O$ preserves Gauss invariance and reverses fermion parity. Put $G=\mathbf1_{\{\|T\|\}}(T)$ and $d_G=\operatorname{Tr}G$. At fixed $N$, $T$ is positive compact with trace-class powers. Thus for each integer $h\ge0$,
$$
 \lim_{n\to\infty}\frac{\operatorname{Tr}(T^{n-h}OT^hO)}{\operatorname{Tr}T^n}
 =\frac{\operatorname{Tr}(G O(T/\|T\|)^h O)}{d_G}.
$$
One first takes this fixed-$N$ limit and subsequently uses the uniform rectangular result. This selects the normalized projection onto all maximal states, including both parities if degenerate.

**Free spectral measure.** For spatial momentum $k$ let $B=1+m+\sum_{i\,\mathrm{spatial\ axes}}(1-\cos k_i)$. The free one-particle excitation energy obeys
$$
 \cosh E_m(k)=\frac{1+B^2+\sum_{i\,\mathrm{spatial\ axes}}\sin^2 k_i}{2B}.
$$
At each momentum the positive excitation energy is the same for both spins. For a single-color selfadjoint quadrature the canonical adjoint interchanges the positive and negative one-particle projections at opposite momenta. Their sum is the identity. The quadrature row has squared canonical length two. Since $E_m(k)=E_m(-k)$, the two opposite momenta have mean positive spectral weight one. Integration gives exactly the normalized Haar integral of $e^{-hE_m(k)}$. The three color species are independent in the free vacuum, and the factor $i$ cancels the ordering sign between the two triples. Hence
$$
 \lim_{N\to\infty}\frac{\operatorname{Tr}(G O(T/\|T\|)^h O)}{d_G}
 =\left(\int_{[-\pi,\pi]^3}e^{-hE_m(k)}\frac{d^3k}{(2\pi)^3}\right)^3 .
$$
Polynomial approximation on $[0,1]$ determines the law of the transfer eigenvalue ratio from these integer moments, including its normalization at $h=0$. The limiting ratio has support bounded away from zero. Its negative logarithm therefore converges weakly to the sum of three independent copies of $E_m(k)$.

**Support and threshold.** Put $a=1+m=2591/2592$, $u_i=1-\cos k_i$. For a specified axis let $t$ and $c$ be the sum and product of the other two $u_i$. Then
$$
 2B^2\frac{\partial}{\partial u_i}\cosh E_m(k)
 =a^2+2a-1+2at+2t^2-2c>0.
$$
The one-particle range is $[M,\log(7+m)]$ with $M=-\log a$. The quadratic coefficient at $k=0$ is
$$
 \lim_{k\to0}\frac{E_m(k)-M}{|k|^2}
 =\kappa=\frac{a^2+2a-1}{4a^2\sinh M}>0 .
$$
The minimum on the spatial torus is unique. For the limiting three-color law $\nu$, scaling all nine momentum coordinates by $\sqrt{x}$ at that minimum gives
$$
 \lim_{x\downarrow0}\frac{\nu([3M,3M+x])}{x^{9/2}}
 =\frac{\pi^{9/2}}{(2\pi)^9\Gamma(11/2)\kappa^{9/2}}
 =\frac1{15120\pi^5\kappa^{9/2}} .
$$
Every open interval meeting the interior of $[3M,3\log(7+m)]$ has positive limiting weight. If $\Lambda_+$ and $\Lambda_-$ are the even and odd maximal transfer eigenvalues, every transition out of a unique-parity maximal space has energy at least $|\log(\Lambda_+/\Lambda_-)|$. If both parities occur there this number is zero. Thus $\limsup_N|\log(\Lambda_+/\Lambda_-)|\le3M$. Also $\operatorname{Tr}(G O G O)/d_G\to0$ by the closed-set bound at energy zero. A lower bound on the parity gap requires control of states with vanishing $O$ overlap.

**More than three particles.** For fixed odd $r$ take a product of $r$ copies of $O$ at sites spaced by $L$ on one spatial axis and multiply by a constant phase making the product selfadjoint. This is an odd unitary singlet. At fixed $L$ the rectangular result applies at every fixed $h$. As $L\to\infty$, free cross-site contractions vanish by the Riemann–Lebesgue lemma at each of the time gaps $0,h$. Wick factorization gives the $3r$th power of the single-momentum integral above. For any open subinterval inside $[3rM,3r\log(7+m)]$ choose a continuous nonnegative test supported there with positive convolution mean. Polynomial approximation in the transfer ratio first fixes a sufficiently large finite $L$ with positive mean and then gives positive weight for all sufficiently large $N$. The intervals for successive odd $r$ overlap because $\log(7+m)>3M$. Consequently every energy in $[3M,\infty)$ is approached by physical opposite-parity transitions from the maximal space. This assertion allows the testing operator to depend on the chosen energy interval.

Signed by OpenAI Codex, independent scientific reviewer for Li Botao, November 30, 2026.
