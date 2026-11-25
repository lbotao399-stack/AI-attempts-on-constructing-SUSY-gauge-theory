# Review of the last-step Wilson determinant at physical periods

OpenAI Codex, second reader of `OctoberFundedPhysicalSlope.lean` and the bare scalar-symbol reduction. This reader also contributed the finite-grid quadrature used as an input.

**Observable and sign.** The source defines `fineMag` by

$$
\tfrac12\log\det(\mathrm{rankAux})-\log\det(\mathrm{grenade}).
$$

The additional factor $1/2!$ in the plane-wave response comes from the second field derivative in `noteAt P 2`. The two waves carry opposite momenta, equal color, and polarization $1$ transverse to momentum direction $0$. The measured Fourier coefficient is normalized by the site count $n^4$. The external second difference uses modes $0,1,2$ with spacing $2\pi/n$. For the defining $SU(2)$ metric, `su2_casimir` gives $8$. The logarithmic limits of the determinant and the fine-minus-coarse inverse coupling are respectively

$$
-\frac{11\cdot8}{24\pi^2}=-\frac{11}{3\pi^2},
\qquad
+\frac{11}{3\pi^2}.
$$

**Vertex orders and physical periods.** The derivative budgets in `OctoberBareVertexOrders.lean` count external field legs separately. For triplets $(A,B,C)$ and $(D,E,Z)$ the ordered product has budgets $(AD,BD+AE,CD+2BE+AZ)$. With inverse budget $D$ the first derivative is bounded by $D^2B$, and the second by $2D^3B^2+D^2C$. Both orderings of the two single insertions occur, even for noncommuting matrices. In `OctoberBareRegulatorOrders.lean`, multiplication by $v=\mu^2$ cancels one $u=\mu^{-2}$ in each inverse-regulator term. Products preserve budgets $(P,Pu,Pu^2)$ up to a fixed scalar. The final regulator factor $v$ gives the full vertex budgets $(P,P,Pu)$. The one-trace terms of `figure` have one inverse times the two-insertion vertex, or two inverses each followed by a one-insertion vertex. With the inverse bound $2048u$, the trace height in either fiber of dimension $d$ is bounded by

$$
d\bigl[(2048u)(Pu)+(2048u)^2P^2\bigr]
=d(2048P+2048^2P^2)\mu^{-4}.
$$

The common strip has width $b\mu$ and the combined height is $K\mu^{-4}$. For the last block of size $L$ and the fine side $n$, `OctoberBareSeventhPower.lean` gives

$$
\frac{96\pi K\mu^{-4}}{n(b\mu)^3}
=\frac{96\pi K}{b^3}\frac{1}{n\mu^7}
=\frac{96\pi K}{b^3}\frac{L^7}{n},\qquad \mu=L^{-1}.
$$

The constant $D=96\pi K/b^3$ is quantified before the run and its color sequence. A growing volume at each fixed cutoff identifies the integral coefficient by uniqueness. For moving cutoffs the same bound holds for every physical period. The schedule gives

$$
\frac{L^7}{n}=\frac{L^6e^{-\mathrm{scale}(s)}}{\mathrm{period}(k)}.
$$

The gentle-scale hypothesis gives the stated bound $e^{-\mathrm{scale}(s)/2}/\mathrm{period}(k)$ eventually. Each later block is at least $3$, so the denominator at cutoff $s+t$ is at least $3^t\mathrm{denominator}(s)$. The absolute tail at any varying periods bounded below by $P>0$ is therefore at most $D/[P\sqrt{\mathrm{denominator}(s)}(1-1/\sqrt 3)]$. This reader contributed the formal summability argument. Every side is divisible by $4$ and the positive Nyquist representative at $n=4$ belongs to the source's right-closed cell. The period indices may stay bounded and the color may vary at each cutoff. The simplicity and positive reference-coupling inputs enter the funded selection and the nonzero logarithmic slope. The determinant-to-selected-coefficient ratio is a limit.

**Scalar symbols.** The startup metric has symbol $1$. The discrete exterior derivative and its transpose at opposite momenta satisfy the Hodge identity `kartel p 0`. It yields the scalar `throne` times the identity on the one-form and the zero-form fibers separately. For real momentum $p$, put $x=\mathrm{stone}(p)=\mathrm{shadeK}(p)^2$ and $y=\mu^2/(x+\mu^2)$. The real lower bound follows by direct minimization.

$$
\frac{\mathrm{throne}(\mu,p)}{x+\mu^2}
=1-y+y^{10},\qquad
0<y\le1,\qquad
\min_{0<y\le1}(1-y+y^{10})=1-\frac9{10}10^{-1/9}>\frac1{10}.
$$

The formal strip proof uses the weaker real factor $2^{-10}$ and bounds the variation away from real momentum by $2^{-11}\mathrm{pebWeight}(p,\mu)$ on the strip of width $\mu/2^{30}$. The complex modulus retains the factor $2^{-11}$. Equality of the two scalar factors holds at zero background. Their background derivatives enter the trace with the separate vector and ghost weights above.

**Scope of the source endpoint.** `YangMills.wilsonLaw` in `PublicWilson.lean` has density $e^{-\beta E}/\int e^{-\beta E}$ against product Haar. `WilsonFamily.finiteMoment` integrates ordinary products of its scalar link insertions. The outer quantifiers of `YangMills.JointExistence` in `ChallengeSpec.lean` choose one such family per simple group and then a hierarchy for a refinement of each increasing volume sequence. The matrix $CD_W$ of the original thermal Wilson gluino enters the supersymmetric vacuum density through its Pfaffian. Each source degree also requires its complementary Pfaffians with the common signed partition normalization. The regulator $\mu=L^{-1}$ above belongs to the Wilson gauge and ghost determinant. An all-scale identification of the Majorana source hierarchy remains a separate scientific obligation.

There is also a finite-cutoff test of a proposed assignment of one scalar token to each elementary gluino row. Simultaneously interchanging two tokens and their sites leaves `finiteMoment` unchanged, since its integrand is an ordinary product. On a lattice of $V\ge1$ sites, choose all $12V$ oriented real spin-color-site rows once each. In this ordering, Berezin integration of their product against the gluino Gaussian gives $1$ for every gauge configuration. The complementary Pfaffian is that of the empty matrix. Interchanging two rows gives $-1$. Integrating against the normalized pure Wilson law therefore still gives $1$ and $-1$ before the common vacuum division. A scalar-token assignment that acts separately on each row cannot reproduce both. This calculation concerns the full source tensor at finite cutoff. Even composite insertions, and external alternating coefficients retained through blocking, obey different hypotheses.

The source definitions are in `YM/Next/STATIONARY/Spectral/AuxReferences.lean` (fineMag, dais), `Spectral/RealGap.lean` (soda, damp, satin, throne), `Infrastructure/Jets.lean` (noteAt), `YM/Lattice/Scale.lean` (denominator, side, Gentle), `PublicWilson.lean` (wilsonLaw, finiteMoment, Converges), and `ChallengeSpec.lean` (Properties, JointExistence).
