# The highest Ward mass coefficients at small and at physical inverse coupling

Li Botao, human operator. OpenAI Codex, research and mathematical review. Input `6e6b8a885167a7d4005d531344b4b8f713c34380`, task cliff40-15, issue 149. The magnetic calculation and growing band are due to the coordinating author, the electric calculation and fixed-order mass constraint to scope_review, and the static transfer comparison and fixed-deficit observation to transfer_review. The independent checks are recorded below.

Use the complete magnetic and electric integrals $B(u),E(u)$ in the [original coefficient formula, (10)–(20)](../b08_theta_interface_control/scope/absolute_original_determinant_anchor.md). They are the unnormalized pure Wilson integrals of the corresponding pair of four-leaf clovers joined by a straight adjoint temporal line of length $u$. Their pure-gauge weight follows exactly from extracting the top mass coefficient in the full Majorana theory. The physical threshold is $3\mid N$, $N\ge36$, with $t=N/3$. For $2\le u<N/2$ the first nonzero Taylor coefficients are

$$
 [\beta^{4u}]B(u)=\frac94\,4^{-4u},\qquad
 [\beta^{4u}]E(u)=-\frac92\,4^{-4u}.
$$

All coefficients of smaller degree vanish. The statement concerns the original unnormalized gauge action, including its constant.

## Coefficient of the Wilson transfer

On the original spatial slice let $K$ denote the independent-link Wilson convolution, $v$ the spatial plaquette weight, $M=v^{1/2}$ and $T=MKM$. In the original pure-gauge transfer the subscripts $0$ and $\mathrm{adj}$ denote the neutral and single static adjoint sectors. The one-link convolution acts on the irreducible representation of dimension $l+1$ by the original scalar $2e^{-\beta}I_{l+1}(\beta)/\beta$, where $I_j$ is the modified Bessel function of order $j$. Its first nonzero coefficient is $1/[2^l(l+1)!]$ in degree $l$.

A forest of spatial links can be gauge-fixed to the identity along its trees. A neutral function on those links that survives gauge averaging is constant. A covariant adjoint section on a tree has zero gauge average because its unpaired static color is acted on by all constant gauge transformations. Equivalently a leaf with its single nontrivial edge representation has no invariant contraction. A nonconstant neutral or a nonzero charged spatial mode therefore needs a cycle. The shortest spatial cycles are the four edges of an elementary square. At total degree four each edge must carry the fundamental. In the charged sector the square must pass through the charged vertex. At its three other vertices the two fundamental ends contract to the singlet and at the marked vertex to the adjoint. The resulting modes are exactly the based square color functions. Thus the order-four coefficient of the charged convolution is $4^{-4}$ times the orthogonal projection onto these modes. In the neutral sector $K$ is its constant-mode eigenvalue times the projection onto constants plus terms starting at degree four. At fixed $N$, the original exponential kernel has a uniformly differentiable Taylor series to every finite order on its compact domain. Inserting the gauge projectors by Haar averaging preserves the Taylor expansion and its Hilbert–Schmidt bounds, including one output derivative.

For the magnetic two-step mark $J_{ij}=MK(vF_{ij})KM$, its leading action is the constant-input projection times $4^{-4}\beta^4 F_{ij}$. All four leaves of $F_{ij}$ lie in the just identified space. For the electric mark $J_{0i}=\beta^{-1}MK\{D_i,v\}KM$, $D_i$ denotes the sum of the original outgoing left and incoming right derivatives at the marked vertex. Acting on a neutral input, $D_i K M$ kills the output of the entire constant-mode projection, including the input multiplier $M$. Its remaining terms start at degree four. The other term in $\{D_i,v\}=2vD_i+(D_i v)$ is determined by

$$
 \beta^{-1} D_i v = v D_i \sum_{\substack{p\\\mathrm{spatial\ plaquettes}}}
                \frac{\operatorname{tr}_{\mathbf2} U_p}{2}.
$$

Consequently the leading electric mark is $4^{-4}\beta^4$ times this last derivative of the trace sum at $v=1$, tensored with the constant-input functional. The two marked spatial links belong to eight distinct spatial plaquettes. Each derivative gives a signed based square color. In the quaternion convention $U_p=wI-i\boldsymbol v\cdot\boldsymbol\sigma$ the squared norm integral of each original leaf color is $\mathbb E_{\rm Haar}|\boldsymbol v/2|^2=3/16$, for the derivative as well as the clover. Cross terms between distinct faces vanish by a link center flip. The resulting sums over spatial planes or electric directions are $3\cdot4\cdot3/16=9/4$ and $3\cdot8\cdot3/16=9/2$, respectively. In the trace of (20) the two marks use eight powers of $\beta$, the $u-2$ charged steps use $4u-8$, and the remaining neutral transfer has leading constant projection of trace one. Reflection reverses the electric mark into minus its adjoint. This proves both coefficients, including their signs. [Independent transfer review](reviews/transfer.md)

Substitution into the [Ward numerator and determinant highest-degree identities](../b08_numerator_conditioning/mass/full_ward_numerator_calibration.md) gives

$$
\begin{aligned}
 [\beta^{8t-8}m^{12N^4-2t}]P&=\frac{81}{4}\,4^{-(8t-8)},\\
 [\beta^{8t-4}m^{12N^4-2t-1}]\widehat\delta&=\frac{81}{2}\,4^{-(8t-4)} .
\end{aligned}
$$

At those respective mass degrees all lower powers of $\beta$ vanish. The full coefficient expressions are $-2 B(t-1)E(t-1)$ and $-4B(t)E(t-1)$.

## Bounds on the prescribed running family

Let $Z_{\rm g}$ be the partition function of the pure Wilson measure appearing in these coefficient integrals. On a single temporal cut the conditional adjoint transport equals a rotation multiplied by $I_3(z)/I_1(z)$, where $z=\beta r$ and the norm $r$ of the six-staple quaternion sum is at most six. The factor is zero for $r=0$. Haar integration gives the scalar from the adjoint character with radial weight $\sin^2\theta\exp(z\cos\theta)$. The value on an inverse link is the transposed conditional matrix. The normalized one-link formula is [already proved in the October research packet](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e0e4f72639e84002fb0f0be4a149721ce29d8c09/n1/research/october_ym_majorana_20261124/wilson/signed_window/one_link_axial_scalar.md).

For $z>0$, $I_3/I_2<1$ follows by integrating by parts in the positive integral for $z^{-2}I_2(z)$: its logarithmic derivative is the mean of $s$ under density proportional to $e^{zs}(1-s^2)^{3/2}$ on $[-1,1]$, and equals $I_3/I_2$. The recurrences $I_1-I_3=4I_2/z$ and $I_1/I_2=4/z+I_3/I_2$ give

$$
 0<\frac{I_3(z)}{I_1(z)}<\frac z{z+4}\le\frac{6\beta}{6\beta+4}=\rho .
$$

The temporal links on the straight line occupy distinct time cuts, so their conditional Wilson law factors given the other links. Every elementary temporal plaquette has both temporal links on a single cut. All $u$ factors are available for the magnetic integral. Keep the two end bonds fixed for the electric integral, whose full clovers may contain them. Each of three clover plane pairs has norm at most four. With positivity from (20) and the original nonzero marks one obtains, on its positivity domain,

$$
 0< B(u)/Z_{\rm g}\le12\rho^u,\qquad
 0<-E(u)/Z_{\rm g}\le12\rho^{u-2}.
$$

The same argument on the six incident links of the gauge projection at the charged vertex bounds the matrix kernel of the charged transfer by $\rho$ times the scalar kernel of the neutral transfer. Indeed at fixed spatial input and output, keeping all other site transformations fixed leaves a single Haar transformation with a six-term Wilson weight and one adjoint matrix. The exterior multipliers $M$ are positive and gauge invariant, so the bound persists after the remaining Haar integrations. Acting on any covariant field, its pointwise norm is a neutral scalar. Hence $\|T_{\rm adj}\|\le\rho\|T_0\|$. This is a static adjoint energy bound on the pure-gauge transfer. [Independent line review and derivation](reviews/line.md)

For each separated complete raw amplitude $\widehat\Phi_u$ at $u=t,t\pm1$, let $k$ count mass powers below its highest possible degree. Then, for sufficiently large admitted $N$, on $\beta=4\log N$,

$$
 \max_{0\le k\le N/(1000\log^2N)}
 \frac{|[m^{6N^4-1-u-k}]\widehat\Phi_u|}{Z_{\rm g}}
 \le C\exp\!\left(-\frac{N}{40\log N}\right).
$$

Here $C$ covers only the fixed source rows and spin contractions. For the proof expand in $m+4$ at infinity to compute coefficients of the full Berezin polynomial. For total closed hopping length $a$, expanding the Majorana log Pfaffian into words gives the absolute majorant $8^a\binom{6N^4+a-1}{a}\le(56N^4)^a$. An open path of length $u+b<N-u$ has at most $b$ steps other than forward in time and fixes its spatial endpoint. There are at most $(1+7(u+b))^b\le(8N^4)^b$ such paths. At least $u-a-b-2$ distinct temporal cuts carry just one hop and no marked clover. Conditional Haar integration on their unique occupied temporal links gives a factor $\rho$ per cut before the remaining integration. Each selected link appears once in the word, and their plaquette sets are disjoint. The $j$ powers lost on translation from $m+4$ to $m$ cost at most $(24N^4)^j$. With $a+b+j=k$ this bounds the coefficient by $C(88N^4)^k\rho^{u-k-2}Z_{\rm g}$. Since $\log\rho\le-1/(6\log N+1)$ and $1/18-4/1000=58/1125>1/40$, the stated bound follows. For a centered sink at mass degree $6N^4-t-k$, the earlier translate enters with deficit $k$, the later with deficit $k-2$ when $k\ge2$. Both are retained. [Independent growing-band review](reviews/band.md)

For $P,\widehat\delta$ use the two independent histories and divide by $Z_{\rm g}^2$. Convolution of the preceding coefficient bounds gives the respective majorants at deficit $k$ from their highest mass degrees, with $u_1+u_2\ge2t-2$. The extra factor $k+1$ is absorbed into $2^k$ for $k\ge1$. Thus the same range of $k$ has the stronger joint bound $C\exp[-N/(10\log N)]$, since $1/9-4/1000>1/10$. This controls a growing band of the actual interacting polynomials on the running sequence. The remaining coefficients and the sign at a mass inside the prescribed cap still require estimates.
