# Ward conditioning at fixed plaquette action

Issue #305. Li Botao (operator), OpenAI Codex (calculation). Input [the reviewed original Ward mass at zero bare mass](ward_mass_response.md) and [the two clover configurations](ward_mass_denominator_patches.md). The source rows, thermal separation $t=N/3$, and the two independent integrations in $\delta=-c_2\tau_1$ are those of the original prescription.

## Opposite readings on the same energy surface

Use the Wilson action variable $S_W/4=\sum_{p\;\mathrm{plaquettes}}(2-\operatorname{Tr} U_p)/2$, so removing the common constant from the original Wilson factor leaves $\exp(-\beta S_W/4)$. On either of the two Cartan families, only the $41$ plaquettes contribute. On each such plaquette $\operatorname{Tr} U_p=2\sqrt{1-h^2\sin^2((j+1/2)\theta)}$. Consequently
$$
 \frac{S_W}{4N^4}=\frac1N\sum_{\substack{0\le j<N\\\mathrm{time\ slices}}}
 \frac{h^2\sin^2((j+1/2)\theta)}
 {1+\sqrt{1-h^2\sin^2((j+1/2)\theta)}}.
$$
Since $0<k<N/2$, the average of the squared sine is $1/2$. Thus
$$
 \frac{h^2}{4}\le\frac{S_W}{4N^4}\le\frac{h^2}{2},
 \qquad
 \frac{d}{dh}\frac{S_W}{4N^4}
 =\frac1N\sum_{\substack{0\le j<N\\\mathrm{time\ slices}}}
 \frac{h\sin^2((j+1/2)\theta)}
 {\sqrt{1-h^2\sin^2((j+1/2)\theta)}}>0 .
$$
Every energy density in $(1/(2\cdot8000^2),1/(4\cdot4000^2))$ is attained exactly once on each family with $1/8000<h<1/4000$. Their exceptional energies where the **full** Pfaffian vanishes form a countable set even after taking the union over both families and every $6\mid N$. Choose one energy density in the complement. At both configurations with that energy the massless joint vacuum weight is positive and both translation-averaged readings have the strict signs computed in the linked calculation.

The nonzero derivative makes $S_W/(4N^4)$ a smooth local coordinate on the original compact link manifold at each point. In those coordinates Haar volume has a strictly positive smooth Jacobian. A sufficiently small product neighborhood consists of an energy interval times an open ball in the other coordinates. Throughout this product the vacuum, the negative averaged $c_2$, and the magnitude of the averaged $\tau_1$ are bounded away from zero with their respective signs. On a smaller interval common to the two product neighborhoods, integration over either ball with Haar Jacobian, full Pfaffian and plaquette collars gives a continuous strictly positive vacuum density in the energy coordinate. The signed $\tau_1$ integrals on the two balls have opposite strict signs at **every** energy in that interval. The Wilson factor has the same positive value on both slices of equal energy. Equivalently one can average the restricted measures over translations and site gauge transformations, since energy and the averaged readings are invariant. These lower bounds on the two local contributions can depend on $N$.

## An exact criterion on unrestricted integrals

For each of the two original readings, push its **undivided**, translation-averaged two-row Grassmann coefficient times $\prod_p w(U_p)\,dU$ forward by $S_W/4$. This defines a finite real signed measure on $[0,N^4/4800]$. The endpoint follows from the $6N^4$ plaquettes and $(2-\operatorname{Tr}U_p)/2\le1/(2\cdot120^2)$. The Laplace transforms of the two signed measures are precisely $e^{-6\beta N^4}Z\,c_2$ and $e^{-6\beta N^4}Z\,\tau_1$. This uses the exponential factor only once for each integral. The signed measure includes every gauge field and its full cofactor.

At each $N$, a transform is identically zero if and only if every nonnegative integer moment of its signed measure vanishes: derivatives at $\beta=0$ give the moments, and the absolutely convergent exponential series gives the converse. If for each $N$ each of the two measures has at least one nonzero moment, its two nonzero entire transforms have at most countably many positive real zeros in total. Under $\beta_N=4\log N/K_0$, each excluded value has one positive preimage. Outside the union of these countable sets over $N$, the unrestricted determinant is nonzero at every cutoff and the original physical Ward mass at bare $m=0$ is exactly zero. Conversely, existence of even one positive $K_0$ with regular massless readings on every stated cutoff implies that neither measure at any such cutoff has all moments zero. This equivalence concerns the exact massless prescription. It supplies no uniform inverse-determinant bound.

Here is a finite-error test for either transform. Each color coefficient vector of an oriented clover has length at most $1/60$, since each of its four terms has length at most $(4/8)/120$ in the original generator basis. Each unit spin row of $\chi$ has Euclidean norm at most $6/60$ and each row of $T_4$ has norm at most $3/60$. The massless unnormalized two-row coefficient is bounded by the product of these norms: in a unitary skew normal form of $CD$, its complementary two-form has skew blocks with scalar entries products of all but one paired singular values. Every such product has magnitude at most one since $\|D\|\le1$. Unitary congruence preserves this matrix norm, including at singular fields. Each spin trace uses four signed unit row pairings, and the centered difference has absolute coefficient sum one. Since $0\le w\le1$ and Haar mass is one, the total variations of the two measures are bounded respectively by $N^3/25$ and $N^3/50$.

For real $\beta\ge0$, integrating the degree-$q$ Taylor polynomial of $e^{-\beta S_W/4}$ therefore leaves an absolute error bounded by
$$
 \frac{N^3}{25}\frac{(\beta N^4/4800)^{q+1}}{(q+1)!}
 \quad\text{for }c_2,\qquad
 \frac{N^3}{50}\frac{(\beta N^4/4800)^{q+1}}{(q+1)!}
 \quad\text{for }\tau_1
$$
in the two **undivided, exponentially shifted** transforms. Taylor's real remainder uses $|d^{q+1}e^{-u}/du^{q+1}|\le1$ for $u\ge0$. Bounds for numerical or interval estimates of the low moments must be added with their actual Taylor weights.

The November massive-QCD theorem `relative_ratio` requires a nonzero physical denominator and bounds the quotient by dividing the undivided residual by that same denominator. Its proof is the identity $A/P-c=(A-cP)/P$. Here the all-field axial identity supplies zero residual at $m=0$. The missing input is a nonzero unrestricted moment for each of the two signed measures at every required $N$. The positive and negative contributions above occur at identical Wilson action, so their local existence alone cannot settle that input. [November `PCACReadout.lean`, lines 61–66, blob `1019e650700fe3a9bcb03a034b5b6c6ee9c1353e`](https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/MassiveCompletion/PCACReadout.lean#L61-L66)

