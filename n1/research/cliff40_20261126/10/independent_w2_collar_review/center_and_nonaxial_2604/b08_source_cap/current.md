# Two full Wilson currents in the original thermal transfer

Independent derivation by OpenAI Codex. Let $Z_m$ be the physical thermal partition of the compact $SU(2)$ theory with one adjoint Wilson–Majorana gluino on the equal-period $N^4$ lattice, $|m|\le1/2592$, $\beta=4/g^2\ge4$. Let $Z_{\rm abs}$ be the same link integral with the modulus of the vacuum Pfaffian. All transfers below use the original antiperiodic time and periodic spatial spin.

**Result.** The bound $\log(Z_{\rm abs}/Z_m)\le C_0\beta N$ suffices for the physical expectation of every separated pair of full bare curvature–gluino current or probe components to have modulus at most $C(C_0)g^2$. Arbitrary relative spatial positions and disjoint original temporal supports are allowed. The hypothesis holds without a sign estimate if $N^3\le C_1\beta$, by the known exponential-in-volume comparison. An unconditional modification of the current and its first-moment error are given below.

## Moving the color generators onto the physical kinetic slice

Write $F$ for the canonical Fock density, $v$ for the spatial Wilson multiplication and $K$ for the product of the one-bond temporal kinetic convolutions. The transfer $T=K^{1/2}vF K^{1/2}$ is positive. Each colored canonical site annihilation operator $c^j$ acts on Fock space and commutes with $K$ and the gauge derivatives. The corresponding coherent slice insertion is precisely $c^jT$; a creation row gives $T c^{j\dagger}$. The constant spin coefficients selecting an original Majorana component can be restored by linearity. [Canonical source dictionary, Eqs. (3)–(4)](../stage35_followup_20261124/sources/wilson_source_compatibility.md)

For an electric clover in plane $0i$ use the project's skew color derivative $D_i^j=L_e^j+R_b^j$ on the outgoing bond $e$ and incoming bond $b$ at its base, with $SU(2)$ generators $-i\sigma_j/2$. The exact four-leaf matrix is the sum of the two transfer insertions $D_i^jT_{O^j}+T_{O^j}D_i^j$, divided by $\beta$. Both signs follow by differentiating the temporal Wilson kernels on the two sides of the row. Rewrite this for the two kinds of coherent row as

$$
\begin{aligned}
\frac1\beta\sum_{j\ \mathrm{color\ axes}}
(D_i^j c^jT+c^jT D_i^j)
&=\frac1\beta\left(2JT-\sum_{j\ \mathrm{color\ axes}}c^j[D_i^j,T]\right),\\
\frac1\beta\sum_{j\ \mathrm{color\ axes}}
(D_i^j T c^{j\dagger}+T c^{j\dagger}D_i^j)
&=\frac1\beta\left(2T\sum_{j\ \mathrm{color\ axes}}D_i^j c^{j\dagger}
+\sum_{j\ \mathrm{color\ axes}}[D_i^j,T]c^{j\dagger}\right),
\qquad J=\sum_{j\ \mathrm{color\ axes}}c^jD_i^j .
\end{aligned}
$$

The contracted $J$ preserves the physical space; $\sum D_i^j c^{j\dagger}=-J^\dagger$. No colored transfer between two marked slices occurs in these kinetic terms. In the remaining terms $[D_i^j,T]=K^{1/2}(D_i^j(vF))K^{1/2}$, with the derivative acting only on the slice multiplication. [Exact temporal clover, Eq. (1)](../wilson_temporal_clover_sources/README.md)

For example, after dividing by $\beta$ the annihilation commutator is the slice insertion of the bounded matrix

$$
H(U)=\frac1\beta\sum_{j\ \mathrm{color\ axes}}
F^{-1/2} c^j\big[(D_i^j\log v)F+D_i^j F\big]F^{-1/2}.
$$

The insertion in the kinetic trace is $K^{1/2}(vF)^{1/2}H(vF)^{1/2}K^{1/2}$. The creation formula uses the adjoint ordering, with the same bounds. The relative one-row factor $F^{-1/2}c^j F^{1/2}$ has uniformly bounded norm, by the relative two-row bound applied to $c^j F c^{j\dagger}$. Also $\|F^{-1/2}(D_i^j F)F^{-1/2}\|\le C$ uniformly. To verify the derivative bound, write $F=L H_B L^\dagger$, $L=\exp(-c^TAc/2)$ and $H_B=\det B\,\Gamma(B^{-1})$, in the canonical convention. Varying either of the two bonds differentiates $A,B$ by matrices of uniformly bounded rank and norm, since only their endpoint rows and columns are affected. The spectrum of $B$ lies in $[1+m,7+m]$. Under congruence by $H_B^{-1/2}$ the derivative of $H_B$ is

$$
\operatorname{tr}(B^{-1}D_i^jB)\,I
-\mathrm d\Gamma(B^{-1/2}(D_i^jB)B^{-1/2}).
$$

Here $\mathrm d\Gamma$ acts by summing the one-particle operator on each exterior slot; its norm for a Hermitian matrix is at most its trace norm. Further, $L^{-1}D_i^jL=-c^T(D_i^j A)c/2$ because the annihilation quadratics commute. Its congruence contribution is bounded by conjugating the two canonical rows by $H_B^{1/2}$ and $H_B^{-1/2}$; this inserts one-particle factors bounded in norm by the spectral bounds for $B$. The finite-rank quadratic has norm bounded by a constant times its one-particle trace norm. Finally $F^{-1/2}LH_B^{1/2}$ is unitary. These bounds give the stated estimate for $D_i^jF$. [Canonical density, Eqs. (1)–(2)](../stage35_followup_20261124/sources/signed_mass_transfer_boundary.md)

The coefficient $D_i^j\log v$ is a sum of at most eight based spatial plaquette imaginary parts, each with coefficient bounded by $C\beta$. For $u_p=1-\operatorname{tr}U_p/2$ the squared imaginary part of a unit quaternion is at most $2u_p$. In the positive original one-slice joint gauge–Fock state with transfer $(vF)^{1/2}K(vF)^{1/2}$ each spatial plaquette has expectation at most $C/\beta$ by the spatial Wilson pressure chord. This chord applies to the elementary deficit itself by halving its whole plane's coupling. Thus both $\langle H^\dagger H\rangle$ and $\langle HH^\dagger\rangle$ are at most $C/\beta$. A magnetic clover times a canonical gluino row has the same bound, using the pointwise relative row bound and the four spatial leaf deficits. [Spatial pressure comparison, §3](../wilson_signed_magnetic_contact/README.md)

For completeness write $(vF)^{1/2}K^{1/2}=U T^{1/2}$ by polar decomposition. Both factors and their adjoints are injective with dense range on the kinematic Hilbert space at fixed cutoff. Thus $U$ is unitary and equivariant for site gauge rotations. A multiplication $H$ as above enters as $T^{1/2}U^\dagger H U T^{1/2}$; its two squared thermal norms equal those in the spatially centered state just estimated.

For gauge-invariant operators $X,Y$ and $0\le s\le N$, the spectral expansion of $\operatorname{Tr}_{\rm phys}(T^{N-s}XT^sY)$, Cauchy–Schwarz and $\lambda_i^{N-s}\lambda_j^s\le(1-s/N)\lambda_i^N+(s/N)\lambda_j^N$ bound its normalized modulus by the product of the larger of the two thermal root-mean-square norms of $X$ and the corresponding maximum for $Y$. Here $\lambda_i$ are physical transfer eigenvalues, and the two norms use $X^\dagger X$ or $XX^\dagger$. The separated clover products above have precisely this form, allowing half-steps for the polar multiplications. Disjoint original strips avoid any shared-slab contact. Each fixed physical canonical current component has only a fixed finite number of terms. It therefore suffices to bound the two squared thermal norms of $J/\beta$ by $C/\beta$.

## Replicating a single electric representation in original time

Let $P_l$ be the Peter–Weyl projection to spin $l/2$ on one spatial bond and $Q(l)=\operatorname{Tr}_{\rm phys}(P_lT^N)/Z_m$. The projection commutes with the gauge constraint. The two terms of $D_i^j$ preserve the representation labels of their respective bonds. The sum of squared generators on one bond equals $l(l+2)/4$. With bounded canonical rows and translation invariance this gives

$$
\max(\langle J^\dagger J\rangle,\langle JJ^\dagger\rangle)
\le C\sum_{l\ \mathrm{representations}}Q(l)\,l(l+2).
$$

For every $N$, Schatten Hölder applied to $T^{1/2}P_lT^{1/2}$ and $T^{N-1}$ gives

$$
Q(l)^N\le\frac{\operatorname{Tr}_{\rm phys}(P_l T P_l)^N}{Z_m}.
$$

In the numerator each of the $N$ kinetic slabs has this bond's convolution kernel replaced by $(l+1)\lambda_l(\beta)\chi_{l/2}(U_p)$. This follows by cyclically composing the projected transfer and using $[K,P_l]=0$ and $P_l^2=P_l$. Restoring the temporal holonomy gives the original Majorana vacuum Pfaffian times the changed scalar kernels. Their absolute values are at most $p_\beta(l)=(l+1)^2\lambda_l(\beta)$. Each erased original temporal plaquette weight is at least $e^{-2\beta}$. Thus exactly

$$
Q(l)\le p_\beta(l)\exp\!\left[2\beta+\frac1N\log(Z_{\rm abs}/Z_m)\right].
$$

The Bessel series in $\lambda_l=2e^{-\beta}I_{l+1}(\beta)/\beta$ gives

$$
I_{l+1}(\beta)\le
\frac{(\beta/2)^{l+1}}{(l+1)!}\exp\!\left(\frac{\beta^2}{4(l+2)}\right).
$$

Put $b=\beta+N^{-1}\log(Z_{\rm abs}/Z_m)\ge\beta$. Using $(l+1)!\ge((l+1)/e)^{l+1}$ gives $Q(l)\le C e^{-c l}$ for $l>C_1 b$ with numerical $C_1$. Indeed $l>C_1 b$ absorbs $2\beta+N^{-1}\log(Z_{\rm abs}/Z_m)$, the Bessel-series exponential and the quadratic prefactor in the factorial. On the remaining labels,
$l(l+2)\le C b\,(\sqrt{\beta^2+(l+2)^2}-\beta)$ by rationalizing the radical. The original signed electric pressure bounds the expectation of this last difference by an absolute constant. Combining the two label ranges gives the quantitative estimates for the original full current and probe components $A,B$,

$$
\mathbb E_Q[l(l+2)]\le Cb,\qquad
\frac{|\langle A(x)B(y)\rangle_m|}{g^2}
\le C\left[1+\frac{\log(Z_{\rm abs}/Z_m)}{\beta N}\right].
$$

This proves the two-current assertion. The original vacuum bound $\log(Z_{\rm abs}/Z_m)\le C N^4$ gives the stated unconditional subdomain. [Electric pressure moment, §4](../wilson_signed_electric_flux/README.md)

For explicit mass dependence apply the pointwise Pfaffian comparison to $m'=|m|+N^{-4}$, then the canonical transfer mass inequality. They give

$$
\log(Z_{\rm abs}/Z_m)\le
6N^4\log\!\left(1+\frac{|m|-m+N^{-4}}{1+m}\right)
\le \frac{6(1+2N^4\max(0,-m))}{1+m}.
$$

Thus the unmodified original separated currents are uniformly controlled on the entire region $\max(0,-m)\,N^3\le A\beta$ for any fixed $A$, without a sign measurement. The domain is intersected with the signed bare interval above. [Pfaffian and transfer mass comparison, Eqs. (3) and (5)](../wilson_temporal_clover_sources/README.md)

## The signed electric contact

Take one colored skew derivative $D=D_i^j$ and retain its original charge frame. The same differentiation of the spatial weight gives $[T,D]=T^{1/2}H'T^{1/2}$, where

$$
H'=-U^\dagger\big[(D\log v)I+F^{-1/2}(DF)F^{-1/2}\big]U,\qquad
\frac{\operatorname{Tr}(P T^N H'^\dagger H')}{Z_m}\le C\beta
$$

with $P$ the Gauss projector. The bound applies to $H'^\dagger H'$ in the physical state because the spatial pointwise norm is bounded by the squared staple sum and the bounded Fock derivative. Define the two terms in the exact clover contact by

$$
a=\frac{\operatorname{Tr}(P T^{N-1}D^\dagger T D)}{Z_m},\qquad
d=\frac{\operatorname{Tr}(P T^N D^\dagger D)}{Z_m}.
$$

Both are nonnegative. In $a-d$ the middle difference is $D^\dagger[T,D]$. Its trace is the Hilbert–Schmidt pairing of $T^{1/2}D T^{(N-1)/2}P$ and $H'T^{N/2}P$, divided by $Z_m$. Consequently $|a-d|\le\sqrt{C\beta a}$ and $a\le 2d+C\beta$. The sum of $d$ over the three colors is bounded by the two incident bond Casimirs estimated above. Substitution in the literal four-leaf contact, including its signed scalar plaquette term, yields

$$
\frac{\big|\langle |F_{0i}(x)|^2\rangle_m\big|}{g^2}
\le C\left[1+\frac{\log(Z_{\rm abs}/Z_m)}{\beta N}\right].
$$

The same bound applies to the full co-located Dirac contact after including the already controlled magnetic planes. This absolute estimate does not assert positivity of the signed local scalar. [Exact contact, Eq. (2)](../wilson_temporal_clover_sources/README.md)

## Uniform modification and the unbounded tail

There is an unconditional regulator for the remaining physical insertion. Multiply each individual bond derivative in $J$ on representation $l$ by $[1+((l+2)/\beta)^2]^{-1/4}$, and denote the result by $J_{\rm reg}$. This preserves the Gauss constraint and all constant spin factors. For $x\ge0$,

$$
\frac{x^2}{\sqrt{1+x^2}}\le2(\sqrt{1+x^2}-1),\qquad
x\big[1-(1+x^2)^{-1/4}\big]\le2(\sqrt{1+x^2}-1).
$$

For the second inequality use $1-y^{-1/4}\le1-y^{-1/2}$ with $y=1+x^2$. The two inequalities and the first electric pressure moment bound the two squared thermal norms of $J_{\rm reg}/\beta$ by $C/\beta$, and bound the two thermal first moments of $(J-J_{\rm reg})/\sqrt{\beta}$ by $C/\sqrt{\beta}$. For the first moments use the operator norm on each pair of fixed incident link labels, where the color generators are finite-dimensional and the canonical rows commute with both label projectors. This proves a uniform $O(g^2)$ two-point bound for the resulting modified full currents at both mass signs with every disjoint separation. The first-moment estimate alone does not control an unmodified pair of unbounded currents. The unmodified critical sequence requires a suitable electric second moment or the sign bound above.

There is also a uniform bound for an unmodified full current tested in a bounded physical transfer-energy interval. Write $\rho=T^N/Z_m$ on the physical space. Restrict a test $B_0$ of operator norm at most one on both sides to transfer eigenstates satisfying $N\log(\|T\|_{\rm phys}/\lambda_i)\le E$, for fixed $E\ge0$. The spectral ratio on this interval gives $\|\rho^{s/N-1/2}B_0\rho^{1/2-s/N}\|\le e^{E/2}$ for every $0\le s\le N$. Polar decomposition of $X$ and Hilbert–Schmidt Cauchy–Schwarz give

$$
\left|\operatorname{Tr}(\rho^{1-s/N}X\rho^{s/N}B_0)\right|
\le e^{E/2}\|\rho^{1/2}X\rho^{1/2}\|_1
\le e^{E/2}
\sqrt{\operatorname{Tr}(\rho|X|)\operatorname{Tr}(\rho|X^\dagger|)} .
$$

Both first moments of $J/\sqrt{\beta}$ are uniformly bounded: with $u=\sqrt{\beta^2+(l+2)^2}-\beta$ one has $l+2=\sqrt{u^2+2\beta u}\le u+\sqrt{2\beta u}$ and $\mathbb E_Q u\le C$. The spatial commutator and magnetic parts already have bounded canonical second moments. Thus at any nonoverlapping insertion time the absolute value of the full original current divided by $g$, paired thermally with such a test, is at most $C e^{E/2}$ at every signed mass. Replacing its kinetic term by $J_{\rm reg}$ changes all these normalized traces by at most $C e^{E/2}/\sqrt{\beta}$. This tests the original current without imposing an average-sign bound.

## A local plaquette insertion with a sharp representation cutoff

Let $L=\lfloor A\beta\rfloor$. Multiply each individual bond derivative in $J$ by its own projection to representations $l\le L$, calling the result $J_L$. Keep the original commutator in both coherent rows. For the annihilation row, changing only $2JT$ to $2J_LT$ adds $2(J_L-J)T/\beta$ to the original four-leaf transfer. This is the replacement $D\mapsto 2D_L-D$ on its left adjacent kinetic slab, namely the slab of $D T_\psi$, with $D_L$ the truncated single-bond derivative. The other term $T_\psi D$ retains its original derivative. For the creation row the modification is on the right adjacent slab of $T_{\bar\psi}D$ by the same rule, while $D T_{\bar\psi}$ retains its original derivative. This uses $[D,c^j]=[P_l,c^j]=[D,K]=[P_l,K]=0$ on the relevant link. It applies separately to the outgoing bond's left generator and the incoming bond's right generator in the original local color frame. Adjoining the annihilation row reverses the slab and the skew derivative, as required by the original ordering.

In temporal gauge let $w_\beta(U,V)=\exp[-\beta(1-\operatorname{tr}(VU^{-1})/2)]$ be a single bond's convolution kernel, and $w_{\beta,\le L}$ its character sum through label $L$. With $D$ differentiating the first argument in the specified left or right frame, the ordinary leaf supplies $q=2Dw_\beta/(\beta w_\beta)$. On just the indicated slab replace its imaginary Pauli component by $2q_L-q$, where

$$
q_L=\frac{2D w_{\beta,\le L}}{\beta w_\beta}.
$$

Multiplication by the original Wilson weight gives exactly $2D w_{\beta,\le L}-D w_\beta$ after the original factor $\beta/2$. A derivative composed on the other side of the convolution kernel acts by minus the derivative in the second argument; simultaneous left and simultaneous right invariance gives the identical first-argument formula for either of the central kernels. Equivalently the new vector is a central radial function times the based plaquette's imaginary vector. Restoring temporal parallel transport therefore retains the original plaquette and its local color frame. Each original Majorana row is a fixed linear combination of the two coherent rows, so this prescribes its full local insertion including all magnetic terms, whose original spatial multiplications enter directly.

For any prescribed $b>0$, choose a fixed $A=A_b$ sufficiently large. On spin $l/2$ each half-Pauli generator has norm at most $l/2$ and the character derivative has modulus at most $(l+1)l/2$. Since $w_\beta\ge e^{-2\beta}$, the Bessel estimate above gives, uniformly in the two links and both frames,

$$
|q_L-q|
\le \frac{e^{2\beta}}{\beta}
\sum_{\substack{l>L\\\mathrm{representations}}}l(l+1)^2\lambda_l(\beta)
\le C_b e^{-b\beta}.
$$

Indeed for $l>A\beta$ the factorial bound gives exponential decrease in $l$ at a rate increasing without bound as $A$ increases. The same conclusion holds after any fixed number $r$ of local group derivatives, with constant $C_{b,r}$. Differentiating a character $r$ more times costs at most $(l/2)^r$, and the reciprocal Wilson factor acquires at most $C_r(1+\beta)^r$ times its original upper bound. A fixed exponential margin in the choice of $A_b$ absorbs both polynomials for every fixed $r$. In particular the first link variation of the modified bare coefficient has the same accuracy. All constants here are independent of $N,g,m$.

With $u=\sqrt{\beta^2+(l+2)^2}-\beta$, the low labels obey $l(l+2)\le C_A\beta u$, and on the high labels $l\le C_A u$. The original physical pressure moment $\mathbb E_Q u\le C$ therefore bounds both canonical squared thermal norms of $J_L/\sqrt\beta$ by $C_A$, and both first thermal moments of $X=(J-J_L)/\sqrt\beta$ by $C_A/\sqrt\beta$. These statements hold for $X^\dagger$ as well. The current divided by $g$ uses $2/(\beta g)=1/\sqrt\beta$ on its kinetic terms. The commutator and magnetic terms already have canonical squared norms at most constants. In particular the separated two-current bound for the modified local insertions is unconditional.

One can regard all three parts of the current as a single midpoint form by removing a half transfer from each side. Moving $J_L$ to that midpoint conjugates it by $T^{1/2}$ or $T^{-1/2}$; these expressions can first be taken on finite physical spectral cutoffs. Its symmetric thermal squared norm is $\|\rho^{1/4}(\cdot)\rho^{1/4}\|_2^2$. The energy-basis Cauchy–Schwarz bound above applies with exponents $N/2-1,N/2+1$, both nonnegative for $N\ge3$. Hence the complete midpoint form of the modified canonical current has symmetric thermal squared norm at most $C_A$.

The original-versus-modified midpoint form also satisfies a symmetric thermal trace norm estimate. To handle the displaced kinetic terms without smearing a test, first note

$$
\mathbb E_Q[l(l+2)\mathbf1_{l>L}]\le C N^3 .
$$

For $\beta\le N^3$ this follows from the full second moment above and $\log(Z_{\rm abs}/Z_m)\le C N^4$. For $\beta>N^3$, the scale $b$ in the replicated Bessel-tail proof is at most a fixed multiple of $\beta$; increase $A_b$ independently of $N$ to majorize that fixed threshold too. The exponentially decreasing tail then gives the displayed estimate. Consequently $\|\rho X\|_1,\|X\rho\|_1\le C N^{3/2}/\sqrt\beta$ by Hilbert–Schmidt Cauchy–Schwarz, while $\|\rho^{1/2}X\rho^{1/2}\|_1\le C_A/\sqrt\beta$ by the polar first-moment estimate. By three-lines interpolation the trace norm of $\rho^s X\rho^{1-s}$ is log convex on $0\le s\le1$; apply Schatten duality on finite energy cutoffs then take trace-norm limits. Moving the insertion by a half-step from the midpoint shifts $s$ by $1/(2N)$ and costs at most a factor $N^{3/(2N)}$ times a constant. Thus

$$
\left\|\rho^{1/2}
\big[\text{original midpoint current}-\text{modified midpoint current}\big]
\rho^{1/2}\right\|_1/g
\le C_A/\sqrt\beta .
$$

Finally let $H_N=-N\log(T/\|T\|_{\rm phys})$ and let $B$ be an arbitrary bounded physical probe. For $\tau>0$ smear its real-time translates in the weak operator sense:

$$
B_\tau=\frac1{\sqrt{4\pi\tau}}\int_{\mathbb R}e^{-t^2/(4\tau)}
e^{itH_N}B e^{-itH_N}\,dt.
$$

For $|s|\le1/2$, $\rho^s B_\tau\rho^{-s}$ has the same integral with Gaussian $e^{-(t-is)^2/(4\tau)}$. This follows on every energy matrix element by the scalar Fourier transform and extends by the uniform bound $e^{s^2/(4\tau)}\|B\|$. At every allowed Euclidean placement the kinetic terms require $|s|\le1/2$ after moving their actual time to the symmetric sandwich. The normalized trace of a canonical original current minus its specified local modification against $B_\tau$ therefore has modulus at most $C_A e^{1/(16\tau)}\|B\|/\sqrt\beta$ at every such placement. A smearing at fixed $\tau$ refers to time in units of the thermal period. These tests and the canonical midpoint norm control a single original insertion. In a pair of original unbounded currents both kinetic tails still require their own estimate.
