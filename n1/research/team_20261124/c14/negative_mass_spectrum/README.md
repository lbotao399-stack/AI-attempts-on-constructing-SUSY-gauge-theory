# Uniform signed Wilson–Majorana source estimates in a larger negative bare-mass window

On the original unfluxed thermal $N^4$ lattice, $V=N^4$, let $m=-t$, $0\le t\le1/2592$. For every fixed $A$ we obtain a volume-independent bound on the **normalized physical source functional in the full canonical radius-two norm** throughout $t\le A N^{-8/5}$. The earlier bound was uniform on $t\le A N^{-4}$. This controls every canonical spin/color monomial, including the vacuum and saturated insertions at Pfaffian zeros. It also permits joint gauge-dependent coefficients. The earlier positive-mass result continues to apply on its stated domain. [Earlier source estimate, (9)–(16)](../../../stage41_physical_20261125/sources/complete_canonical_curvature_bound.md)

This is a component of [C14](../../../../milestones/catalog.md#c14), on the Wilson–Majorana route, for [Issue 14](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/14). Input main at 8a3955f7e378c1e7779e4e9123f4a83a8ce63e84, with priority given to the signed physical-source normalization. All links and source variables belong to the unblocked physical Wilson operator. The user requested this research with OpenAI Codex. The slice comparison, source profiles, and finite checks were developed by separately tasked Codex agents. Independent scope and reproducibility records are in [review.md](review.md).

## Statement

Use the normalization of the original thermal Wilson–Majorana integral, periodic space, antiperiodic time, $N\ge3$, $g>0$. For a finite source polynomial $Q(U,\lambda;\eta)$ the norm $\|Q\|_{2,\rho}$ is the supremum over compact backgrounds of the sum of absolute canonical coefficients, weighted by $2$ per original gluino variable and the prescribed radii $\rho$ on external source tags. The empty coefficient is included. The output has the same external-tag norm. Put
$$
 \mu=128/V,\qquad u=t+\mu,\qquad
 E_N(t)=\frac{48e}{1-t}\left[Nu+(128\pi)^{3/2}Vu^{5/2}\right].
$$
Then, with the original **signed** physical partition in the denominator,
$$
 \boxed{\ \|\langle Q\rangle_{-t}\|_\rho\le e^{E_N(t)}\|Q\|_{2,\rho}.\ } \tag{1}
$$
In particular the ratio of absolute to signed vacuum partitions is at most $e^{E_N(t)}$. On the stated window $u\le (A+128)N^{-8/5}$, so the two terms in brackets cost at most $A+128$ and $(128\pi)^{3/2}(A+128)^{5/2}$. The constants are large. The power of $N$ is the improvement.

## From a positive comparison to all signed source coefficients

The [transfer proof](reduction.md) constructs a real, spin-scalar, gauge-covariant positive semidefinite mass correction $B=2uP$ using a spectral projection on each individual time slice. Write $D=D_W(-t)$, $D_*=D+B$, $H_*=\operatorname{Re}D_*$ and $G_*=D_*^{-1}$. The proof gives $H_*>0$, $B\preceq2H_*$, a strictly positive oriented comparison Pfaffian $p_*$ at each compact field, and $1\le Z_*/Z_{-t}\le e^{E_N(t)}$. This comparison changes the auxiliary integration weight only. The numerator treated below is an original signed-mass insertion.

**1. Resolve the singular values that can enter the source.** For $0\le z\le1$ set $D_z=D_*-zB$ and $J_z=I-zB^{1/2}G_*B^{1/2}$. The two determinants satisfy $\det D_z/\det D_*=\det J_z$. From $G_*+G_*^\dagger=2G_*^\dagger H_*G_*$,
$$
 I-J_z^\dagger J_z=zB^{1/2}G_*^\dagger(2H_*-zB)G_* B^{1/2}\succeq0.
$$
Thus all singular values of $J_z$ are at most one. They come in equal pairs: $D_*^T C=CD_*$ and $B$ is real, symmetric and commutes with the unitary charge matrix $C$, so $CJ_z$ is skew. Denote the ascending pair values by $a_1,\ldots,a_n$, $2n=12V$. In modulus $|p_z|/p_*=\prod_i a_i$.

For nonsingular $D_z$ put $X_z=H_*^{1/2}D_z^{-1}H_*^{1/2}$. The norm of $X_0$ is at most one since the Hermitian part of $H_*^{-1/2} D_* H_*^{-1/2}$ is the identity. The exact inverse identity gives
$$
 X_z=X_0+zX_0 H_*^{-1/2} B^{1/2} J_z^{-1}
       B^{1/2} H_*^{-1/2}X_0.
$$
Both outside mass factors have norm at most $\sqrt{2}$. In the singular-value min–max formula, adding a norm-one matrix increases each singular value by at most one. It follows that the $i$th *descending pair* of $X_z C^{-1}$ is bounded by $1+2/a_i\le3/a_i$. Here $H_*$ is real symmetric and spin scalar; $X_z C^{-1}$ is skew and right multiplication by $C^{-1}$ preserves singular values.

**2. Keep the entire exterior polynomial.** Let $R$ be any $2k$ original source rows, including gauge-dependent rows at fixed links. Apart from the convention-dependent Wick sign of modulus one, their coefficient is $p_z$ times the Pfaffian of $R D_z^{-1} C^{-1}R^T$. For a skew matrix $M$ the absolute Pfaffian of $S M S^T$ is at most the product of its $k$ largest singular pairs times the product of the $2k$ Euclidean row norms of $S$. Indeed, factor dependent rows out (their alternating coefficient vanishes), apply QR to the remaining row span, and use the first $2k$ singular values to bound the compression determinant. Take $S=RH_*^{-1/2}$. Multiplying by $|p_z|$ cancels the first $k$ inverse pairs exactly in the **bound**. The remaining $a_i$ are at most one. Hence
$$
 |p_{z,R}|\le p_*\,3^k \prod_{j=1}^{2k}\|R_j H_*^{-1/2}\|_2. \tag{2}
$$
The original coefficient is a bordered Pfaffian polynomial in $z$. Since $\det D_0\ne0$ when $D_0$ denotes $D_{z=0}=D_*$ here, it has at most finitely many singular values of the interpolation parameter. Continuity of the polynomial extends (2) to $z=1$ even when $D_W(-t)$ has a kernel. Odd coefficients vanish by parity. No inverse of a singular physical operator occurs in the resulting estimate.

**3. Pay the unchanged source radius.** Write $W=\operatorname{Re}D_W(0)$ and $a=1023/1024$. By construction $H_*\succeq aW+\mu I$. The [thermal covariant Green diagonal bound, (4)–(8a)](../../../stage41_physical_20261125/sources/complete_canonical_curvature_bound.md) dominates each site block of the resolvent of $W$ by the periodic scalar sum. The nonzero-momentum contribution costs at most $505/384$. Keeping the comparison zero mode gives, for any unit canonical row $e$,
$$
 \|eH_*^{-1/2}\|_2^2\le \frac{505}{384a}+\frac{1}{V\mu}
                 =\frac{520189}{392832}.
$$
The cost of an inserted pair divided by its canonical weight is at most $520189/523776<1$. At each fixed background all terms of $Q$ can therefore be bounded against the *same* positive density $p_*$. Sum absolute coefficients before taking the gauge supremum and finally use $Z_*/Z_{-t}$. This proves (1) with the source and gauge aggregation of the original canonical norm.

## What the physical functional does on flat fields

There is a distinction between growth of the auxiliary partition ratio and growth of the physical source norm. Take $1/V\le t\le1/2592$. For every fundamental-flat configuration the normalized canonical functional at fixed links has norm exactly one. On a fixed torus at this fixed mass its original interacting gauge average satisfies
$$
 \lim_{g\downarrow0}\|\langle\,\cdot\,\rangle_{-t,g}\|_{\rm can\to ext}=1. \tag{3}
$$
This is an ordered, finite-volume limit. Along the same weak-coupling limit on each fixed torus, the [lower bound for the auxiliary partition](sharpness.md) can grow exponentially in $V u^{5/2}$ as the torus is enlarged.

To prove (3), simultaneously diagonalize the commuting flat holonomies on the periodic cover with the thermal spin twist. In a shifted momentum sector put $w_i=1-\cos p_i$ and $w=\sum_i w_i$. The scalar eigenvalue of $D^\dagger D$ is
$$
 (w-t)^2+\sum_i\sin^2p_i
 =t^2+2(1-t)w+2\sum_{i<j}w_iw_j .
$$
Thus $D$ is normal, invertible and $|D|$ is real symmetric and spin scalar in the real link frame. The oriented vacuum $p_{-t}$ is positive on the flat set, as shown in the [flat-holonomy proof](sharpness.md). Every unit local row $e$ obeys
$$
 \|e |D|^{-1/2}\|^2
 \le \frac{1}{Vt}+\sqrt{\frac{505}{768(1-t)}}<4.
$$
Indeed the positive heat-kernel integral for $(t^2+2(1-t)W)^{-1/2}$ bounds its diagonal by the untwisted periodic scalar sum. Separate the zero momentum. Apply Cauchy–Schwarz to the nonzero summands and then the cited bound $V^{-1}\sum_{p\ne0}w(p)^{-1}\le505/384$. This argument covers all allowed holonomies. The matrix $|D|^{1/2}D^{-1}C^{-1}|D|^{1/2}$ is skew unitary. The exterior determinant estimate in step 2 now costs at most $4^k$ per $2k$ canonical rows, with vacuum coefficient one attaining the norm.

Finally $M(U)=\max_I |p_{-t,I}(U)|/2^{|I|}$ is continuous on the full compact configuration space, including rough fields at which the vacuum Pfaffian vanishes. On every flat field $M=p_{-t}>0$. The pure Wilson gauge probability concentrates on the flat set as $g\downarrow0$ at fixed $N$ (see the proof of the partition lower bound). Every limiting probability is supported there, where $p_{-t}$ has positive minimum. Hence $\int M\,d\gamma_g/\int p_{-t}\,d\gamma_g\to1$. The physical canonical operator norm lies between one, attained as a lower bound by the vacuum input, and this ratio, even for gauge-dependent source coefficients. This proves (3) without choosing a limiting distribution of flat holonomies. A joint limit with $t$ or $N$ varying requires a quantitative estimate away from the flat set.


In fact the approach to one at fixed $N,t$ is exponential in $1/g^2$. Every nonempty even monomial has a strict margin below its canonical weight on the flat set, from the strict diagonal bound above. Odd monomials vanish. By compactness, finiteness of the list of monomials, and positivity of $p_{-t}$, there is a common open neighborhood of that set on which $M=p_{-t}>0$. If its complement is nonempty, let $b>0$ be the minimum there of the nonnegative Wilson plaquette action in the convention with density $\exp(-\beta S)$, $\beta=4/g^2$. The open set $S<b/2$ has positive Haar volume. Comparing these two sets gives pure-gauge probability $O_{N,t}(e^{-\beta b/2})$ for the complement. The normalized pure-gauge mean of $p_{-t}$ is bounded below for large $\beta$ by the compact-flat argument above. The same tail then bounds the physical norm excess above one, and also $Z_{\rm abs}/Z_{-t}-1$. The energy threshold $b$ depends on $N,t$; no uniform lower bound for it on the interacting critical trajectory has been established.

## Scope and checks

On curved backgrounds a separate [local source estimate](curved_fields.md) gives $M(U)=|p_{-t}(U)|$ whenever $Vt\ge8$ and every adjoint plaquette defect is at most $t/120$. This result controls all canonical source coefficients on that set. Its use in the unrestricted critical measure still requires the sign and the contribution from its complement.

The [low-mode profile estimate](profiles.md) treats the actual unlifted near-zero singular spaces at fixed sites and their source minors. The [comparison transfer](reduction.md) also identifies the spatial rank cost and the limitation of paying its supremum independently on every slice. In particular (1) does not imply uniformity on the putative additive critical scale $t\asymp g^2$ when $N^4g^5$ grows. The missing C14 step is a bound for the actual physical test rows and signed normalization along a common critical trajectory. C15–C17 additionally require admission of the full interacting output, a tuned physical recursion, and an arbitrary-depth induction. No score revision is requested.

Run **python3 -I -B verify.py** in this directory. The program uses NumPy, SciPy and SymPy. It checks the actual thermal finite matrix on flat-holonomy and curved backgrounds, plus exact finite Fock and bordered-Pfaffian examples. The analytic proof supplies the all-volume, all-degree statement.
