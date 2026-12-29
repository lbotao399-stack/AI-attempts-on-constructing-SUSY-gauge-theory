# A relative floor for a localized two-instanton insertion

This is a deterministic result for the displaced **smooth comparison** plane at one fixed, sufficiently fine observation spacing. Both fillings use the same four antiperiodic spin signs, exterior links, coefficient history and metric. The main result below strengthens the identity-exterior argument to a finite buffer with a bound on the **reference** Green operator. The proof does not require tightness of the inverse columns on the finite tori. It applies, for example, to matched flat Cartan exteriors down to effective momentum $c/n^2$.

The [independent audit](AUDIT.md) proves the opposite-mode exclusion from the specified uniform estimates, verifies the physical conventions, and separates this conclusion from the full integrated observable. [SOURCES.tsv](SOURCES.tsv) records exact source intervals. Names such as Bands, Stationary and Sparse below use its first column.

## 1. Statement and order of choices

Use the two unmodified, disjoint, equal-duality cut-off BPST balls of Charge and Chiral, oriented so that the unwanted Weyl chirality is plus. The smooth geometry and the sufficiently small common instanton size are fixed first. Choose one sufficiently fine permitted spacing $a=a_s$, with $s<N,\ M=L^{N-s}>1$. All statements below are at this fixed $a$. The torus has $n^4$ sites. Use the weak unrepaired stationary fields of the audit, with a common strictly small cap, path bounds and positive exponential rates. Allow the coefficients and $M$ to vary within these bounds.

Write $P_i$ for the orthogonal projections onto the actual stationary planes
$$
 W_i=(1+C_i)\operatorname{ran}H_i,\qquad H_i=P_M(U_i),\qquad
 C_i=(1-H_i)G_s(U_i)H_i,\qquad i=0,1 .
$$
Here $0$ is the reference, $1$ the insertion. Put $B=P_0|_+$, $T=P_1|_+$, mapping plus spin into full spin. Denote the inverse of $B$ on its range, extended by zero on the orthogonal complement, by $L_0$. This $L_0$ is unrelated to the blocking factor $L$.

Fix a finite centered set $E$ containing the endpoints of the links changed by the insertion, including its transition region. Use $J_\sigma(x)=e^{-\sigma d(x,E)}$ in lattice units. Centered cube coordinates and ordinary distance on the cover can be used everywhere. The torus distance to a fixed centered set differs by at most a constant depending on $E$, which suffices in the weighted estimates. For the statements with a varying mesh use the infinite-lattice distance in the audit.

**Finite-buffer theorem.** There is an exponent $\alpha>0$ from the uniform locality estimates. Fix $0<\sigma<\alpha$ and $D<\infty$. Impose the following conditions.

* The two fillings agree off the fixed changed links. Use one common frame in the buffer. Compare the reference there with the identity, and the insertion with the sampled two-ball connection in fixed site frames. Both link errors are at most $\epsilon$ in that frame. There is no flatness requirement beyond the buffer, subject to the global weak-field and Green conditions here.
* The reference plane has complex rank $6n^4$. Its plus column $B$ is injective and
  $$
                  \|J_\sigma L_0\|\le D.                         \tag{1}
  $$
  In particular (1) concerns only the uncharged reference. No target inverse or minor is assumed.

There exist one finite buffer radius $R$, one $\epsilon>0$, a minimum side and $\gamma>0$, independent of all later sides and depths, such that
$$
      \|T x\|^2\ \ge\ \gamma\|B x\|^2\qquad(x\in V_+).             \tag{2}
$$
The link tolerances apply throughout the radius-$R$ buffer including the patch. A common local gauge change of both fillings has no effect on the conditions. Equivalently, for $A_i=P_+P_iP_+|_+$,
$A_0^{-1/2} A_1 A_0^{-1/2}\ge\gamma I$.
The constants may depend on the chosen patch, spacing, cap, rates and $D,\sigma$. A smaller allowed collar or a larger buffer is harmless. The statement is existential.

A sufficient reference-only test for (1) is
$$
   \sum_x e^{-2\sigma d(x,E)}
       \operatorname{tr}_{+,\,\mathrm{color}} A_0^{-1}(x,x) \le D^2.
$$
Indeed this sum is exactly $\|J_\sigma L_0\|_{\rm HS}^2$. Each term uses the reference compression with its own exterior. On the actual law a probability estimate for this test would have to hold jointly with the buffer event at the resulting $D$. Choosing a new $D$ after observing a small buffer probability can change the required buffer.

The proof has three parts. The localized comparison comes from the stationary construction. The ordinary infinite-lattice kernel is excluded in [AUDIT.md](AUDIT.md), §§2–4. The passage from the finite columns to that kernel is proved below and formalized in Lean.

## 2. Uniform localization of the difference

Take $J=J_\alpha$, with the exponent decreased as necessary. In particular the following bound holds uniformly in $n,M$ for fixed $E$:
$$
     \|J^{-1}(P_0-P_1)J^{-1}\|\le B_* .                           \tag{3}
$$
For the pre-sign matrix of Bands, a difference of transports has to visit a changed link. The sum of distances of its endpoints to $E$ is bounded by the path length in the periodic metric. Uniform exponential Fourier moments, averaging over orders, and absolute row and column summation pay for both weights. The factors for spin windings have modulus one. For a contour resolvent $R_i$, each $J^{\pm1}R_i J^{\mp1}$ is uniformly bounded. Indeed the distance function is Lipschitz, so exponent conjugation of the matrix changes its norm by $O(\alpha)$ by the first exponential moment. Use a contour a fixed distance from the spectra, then the Neumann bound. The resolvent difference has a middle pre-sign difference with two weights and these conjugates on either side. Integration proves (3) for $H_0-H_1$.

For $G_s(U_0)-G_s(U_1)$ the coefficients are common. A different term must have an endpoint path, a transporter to a curvature label, or the label loop visiting the changed links. The sum of endpoint distances is at most a constant times $1+m$ for the connected length $m$ of Stationary. Full-period labels already cost at least $n$. Use its forward and reversed row bounds at a smaller rate. This reasoning also works when the unchanged exterior has nonzero curvature. It would fail for an arbitrary change of the coefficients between the two fillings. Products preserve the estimate by telescoping, using bounded conjugates of the other terms. Apply this to $C_i$ and
$$
       P_i=(H_i+C_i)(I+C_i^* C_i)^{-1}(H_i+C_i^*).
$$
Here the inverse on the ambient space is identity on the complement of $H_i$, and its conjugates are controlled by the same small perturbation argument from the gap 1. The inverse difference uses the resolvent identity. This proves (3). Uniform exponential off-diagonal bounds for the individual projections follow by conjugating with distance from any one site.

On the finite box set $Y=J^{-1}(B-T)L_0$. By (1) and (3), $\|Y\|\le B_*D$. Indeed $J L_0$ is bounded by (1). Since $L_0 B=I$ on the finite domain,
$$
               B-T=JYB,\quad B L_0 B=B,\quad \|B L_0\|\le1 .      \tag{4}
$$
Extend each finite column, inverse and $Y$ by zero on the complement of the centered box in the respective infinite spaces. Keep $J$ fixed on the whole lattice. All three identities persist. They give the data of Lean's **Box** with $C=B_*D$ by restriction to real scalars. In particular $\|T v\|\le(1+C)\|Bv\|$. For a reference of the stated rank the range of $B$ is exactly the occupied plane, so $B L_0=P_0$ even after zero extension. This identity is why no convergence of the finite inverses is needed.

## 3. Compactness proof in the full spin space

If (2) failed for all choices, take buffer radii tending to infinity, errors tending to zero, increasing minimum sides large enough for the buffers, and relative quotients tending to zero. Choose $x_j$ with
$\|B_j x_j\|=1,\ \|T_j x_j\|\to0$.
There is no bound on $\|x_j\|$. After extending the buffer frames, the links converge on every fixed region to the identity and the chosen smooth patch respectively. Along one subsequence the free symbols converge with every fixed derivative by the uniform strip bounds. Extract the common stationary coefficients locally by diagonalization on fixed finite lengths. Alternatively extract local operator entries directly, with the row estimates of the audit. Exponential tails control the columns on finite inputs, including the receding cuts. Contractions then converge strongly on every fixed input. This gives
$$
    B_j\longrightarrow B_\infty=P^f|_+,\quad
    B_j L_{0,j}=P_{0,j}\longrightarrow P^f,\quad
    T_j\longrightarrow T_\infty=P^{\rm patch}|_+ .
$$
The reference has zero limiting curvature rows. Local limits at the insertion obey all the stationary estimates of the audit even when the coefficients are nonunique. In particular $T_\infty$ is injective for the chosen $a$.

The set $J\overline{\mathbb B}_C$ in full spin $\ell^2$ is compact. Finite truncations give uniformly vanishing tails. If $Jy_j\to w$, then $\sum_{x\in K}\|w(x)/J(x)\|^2\le C^2$ on every finite $K$, so $w=Jy$ for some $\|y\|\le C$. The image itself is closed, a point used in **MatchedLimit.compact**. By (4), after passage to a subsequence,
$$
             B_jx_j-T_jx_j\to w=Jy,\quad B_jx_j\to w,\quad\|w\|=1.
$$
Since $B_j L_{0,j}$ fixes $B_j x_j$ and is contractive, $P^f w=w$.

The limiting projected equation is solvable on **every** $Jy$. In Fourier variables write $b(p)=P^f(p)|_+$ and $d(p)I=b(p)^*b(p)$. Sparse gives $d(p)\ge c\sum_\mu(2-2\cos p_\mu)$. The limiting free projection has half rank, so $b(p)d(p)^{-1}b(p)^*=P^f(p)$ off zero. Take
$$
           \widehat z(p)=d(p)^{-1}b(p)^*\widehat{Jy}(p).
$$
The multiplier norm is $1/\sqrt{d(p)}$. Cauchy–Schwarz gives $Jy\in\ell^1$ and bounded Fourier transform. The square of $1/|p|$ is integrable in four dimensions. Thus $z\in\ell^2_+$, $B_\infty z=P^f Jy$, which is **MatchedLimit.solve**. For the extracted $w$ this means $B_\infty z=w$. Then $B_j(x_j-z)\to0$, so by (4) also $T_j(x_j-z)\to0$. Hence $T_\infty z=0$, contradicting $\|B_\infty z\|=1$. This proves (2).

In **matched_relative_floor** the natural index may denote precision $k$ with radius at least $k$, errors at most $1/(k+1)$ and side at least $4(k+\operatorname{diam}E+1)$. Taking one sufficiently large $k$ gives the fixed finite buffer and tolerance. This quantifier order does not condition on flatness out to the growing torus boundary.

## 4. The direct lift and the borderline example

An independent route, **relative_floor**, uses compact convergence of $L_{0,j}J$ when available. Replace $x$ by $v=L_0(B-T)x$. Equation (4) gives
$$
  B(x-v)=B L_0 T x,\qquad
  \|Bx\|\le\|v\|+\|Tx\|,\qquad \|Tv\|\le(2+C)\|Tx\|.
$$
The inputs $YBx$ to $L_0J$ are bounded under relative normalization. Operator norm convergence to a compact map makes $v$ precompact, so the limit is an ordinary nonzero opposite mode. This works at identity exterior. The inverse multiplier $d_M^{-1}b_M^*$ has norm at most $C/|p|$, and each inverse column has squared norm from the ball $|p|\le 2t$ bounded by $C t^2$ by dyadic counting on the AP grid. At fixed $t>0$ cut away the low ball smoothly. Uniform derivative bounds give arbitrarily fast polynomial decay of the resulting Fourier coefficients. Signed periodization of these coefficients gives convergence in $\ell^2$ for every fixed column on any symbol subsequence. Summing columns against $J^2$ by dominated convergence yields Hilbert–Schmidt convergence, hence compact norm convergence. This also verifies (1) for every fixed $\sigma>0$.

For a wider test of (1), take commuting SU(2) Cartan holonomies represented by constant links with adjoint shifts $\pm\theta$, $\theta_\mu=O(1/n)$, in addition to the neutral grid. Gauge them to cuts far from the insertion, with the identical cuts for both fillings. Suppose the least norm of any effective momentum modulo $2\pi$ satisfies $\delta_n\ge c_0 n^{-2}$, $c_0>0$. The transported undressed reference is the free multiplier on these shifted grids. The normalized sum of $1/d_M$ is bounded by
$$
    C\left(1+\frac{1}{n^4\delta_n^2}\right).
$$
Indeed the ball of radius $O(1/n)$ contains a bounded number of modes per color, and every larger dyadic radius $r$ contributes at most $C r^2$. Consequently every row of the undressed partial inverse has bounded $\ell^2$ norm, hence its $J_\sigma$-weighted operator norm is bounded. In the flat reference only winding labels can contribute to the stationary graph, so the change in the column has norm $O(e^{-c n})$. The undressed column $B^f$ satisfies $\|B^f x\|\ge c\delta_n\|x\|$. Therefore $\|B^f x\|\le 2\|Bx\|$ for all sufficiently large sides, and the weighted inverse bound transfers by $\|J_\sigma x\|\le D_f\|B^f x\|$, evaluated at $x=L_0 y$. The reference rank is unchanged.

At $\delta_n\asymp n^{-2}$ a resonant inverse column can carry order-one norm on a spread-out plane wave. Its Fourier coefficient is of size $n^{-2}/\delta_n$ for a suitable spin-color input. The normalized wave tends weakly to zero in centered coordinates, so such columns cannot be strongly precompact. The compact-source argument in §3 still applies. In contrast the detuning $n^{-3}$ in Floor violates (1) already on a charged plane wave, since the quotient of the weighted input norm by the reference output norm grows like $n$. This is a failure of the sufficient hypothesis. It says nothing by itself about the matched quotient in that more singular regime.

For an explicit check against an **unmatched** denominator use the Cartan family of Ultrasoft, with $\theta_1=\pi/n+n^{-3}$ and the other three angles $\pi/n$. A normalized charged plus wave of raw AP momentum $-(\pi/n,\ldots,\pi/n)$ has reference column norm $O(n^{-3}+e^{-cn})$ by Bands at zero. Its change under the insertion is $O(n^{-2})$ by (3). The identity reference on that raw wave has squared norm at least $c n^{-2}$, so the mismatched squared quotient vanishes as $O(n^{-2})$. Even in the identity case a lowest AP wave gives target norm $O(n^{-1})$ by the same localized estimate. In particular (2) gives no volume-independent absolute gap.

## 5. A fixed set of sparse roots

This part uses the rank transfer in the audit, and the unobserved minus cap from Sparse at the prescribed stride. The argument also covers the critical Cartan example. Equation (2) makes $P_+|_{W_1}$ onto. For rank $6n^4+8$, the excess $U=W_1\cap V_-$ has complex dimension eight. Write the rank-$6n^4$ reference as the graph of $X:V_+\to V_-$. Then $L_0=[I,X^*]$, because the graph projection of $(v,w)$ has first coordinate $(I+X^*X)^{-1}(v+X^*w)$. Thus $\|XJ_+\|=\|J_+X^*\|\le D$, using the restrictions of $J=J_\alpha$.

For $u\in U$ put $P_0(0,u)=(p,Xp)$. From (3) the difference is
$$
        (-p,u-Xp)=(J_+a',J_-b'),\qquad
        \max(\|a'\|,\|b'\|)\le B_*\|J_-u\|.
$$
Hence $\|u\|\le (1+D)B_*\|J_-u\|$. Choose $0<\lambda\le1$ with $\lambda(1+D)B_*\le1$. This is local mass without any inference of tightness of the entire inverse.

Take a real cutoff $\chi=1$ to distance $R'$ from $E$, zero beyond $2R'$, with Lipschitz constant $O(1/R')$ in lattice units. The tail of $J$ yields $\|J_-u\|\le\|\chi u\|+\lambda\|u\|/2$ for fixed large $R'$. Decompose $\chi u=r+e$ into observed and unobserved minus slots. For $Q=(1-P_1)|_-$, Sparse gives $\|Qe\|\ge\beta\|e\|$, $\beta=\sqrt{c_K}\le1$. Uniform first exponential moments and the commutator with $\chi$ give $\|Q\chi u\|\le C\|u\|/R'$. Increase $R'$ once so this is at most $\beta\lambda\|u\|/4$. Consequently
$$
     \beta\lambda\|u\|/2\le\beta(\|r\|+\|e\|)
        \le 2\|r\|+\beta\lambda\|u\|/4 .
$$
The fixed sparse roots within distance $2R'$ thus detect $U$ with least singular value at least $\beta\lambda/8$. This is **sparse_capture**. The side minimum can be enlarged after fixing the support.

For completeness, put $h=\beta\lambda/8$ and let $m$ be the number of observed quaternionic site-color lines in that set. On any residual quaternionic subspace of dimension $k$, the sum of squared row norms is at least $k h^2$ by testing an orthonormal basis. Pick a row of norm at least $h/\sqrt m$ and restrict to its kernel, repeating four times. Earlier rows vanish on each residual subspace. The paired complex minor has modulus at least $(h^2/m)^4$ by triangular elimination, since each quaternionic pivot contributes its squared norm. The choice can depend on the field, so the fixed object is the finite roster of complete lines with a lower bound on the maximum modulus. The sign and color conventions of Probe still apply.

## 6. Determinant consequence and limits of the statement

The relative compression differs from the identity by
$$
 (J_+ A_0^{-1/2})^*
 [J_+^{-1}(A_1-A_0)J_+^{-1}]
 (J_+ A_0^{-1/2}) .
$$
Since $L_0 L_0^*=A_0^{-1}$, (1) bounds $\|J_{\sigma,+}A_0^{-1/2}\|$. The extra weight $J_{\alpha-\sigma,+}$ has uniformly bounded Hilbert–Schmidt norm for fixed $E$. Thus the displayed difference has trace norm at most a fixed $C_E$. Equation (2) gives $|\log\det(A_0^{-1/2} A_1 A_0^{-1/2})|\le C_E\max(1,\gamma^{-1})$ by the scalar mean value bound. With all plus slots and the selected four extra paired lines the determinant splits triangularly along $U^\perp\cap W_1$ and $U$. Relative to the reference vacuum wedge the normalized-plane modulus is at least
$$
                  (h^2/m)^4 e^{-C_E\max(1,\gamma^{-1})/2}.
$$
For displaced wedges the extra Gram factors are also controlled in **ratio**. The proof of (3) gives the same double weight for $C_1-C_0$, hence bounded trace norm by two square-summable weights. Then $C_1^*C_1-C_0^*C_0$ has bounded trace norm. Integrate the derivative of $\operatorname{Tr}\log$ on the straight segment between $I+C_i^*C_i$, whose inverse norms are at most one. The determinants on the ambient space equal the occupied determinants because the complement contributes identity. This argument does not assume the reference displacement vanishes on a nonflat exterior.

These are stationary wedge estimates. They give neither a lower bound on the full corrected density nor the probability of (1). See [the audit](AUDIT.md#5-what-is-still-needed) for the precise remaining steps.

## 7. Formal scope and replay

* [Sprint29RelativeLift.lean](../XuGap/Sprint29RelativeLift.lean) proves the direct finite correction, compact subsequence, ordinary kernel contradiction and uniform relative Gram floor. Eight theorem reports.
* [Sprint29MatchedRange.lean](../XuGap/Sprint29MatchedRange.lean) imports the first file. It proves the compact-source variant through limiting range compatibility, including the uniform squared inequality over a family of boxes. Five reports.
* [Sprint29SparseCapture.lean](../XuGap/Sprint29SparseCapture.lean) proves complex adjoint duality, local minus mass and the cutoff-to-sparse lower bound. Four reports. It has no dependency on the first two files.

The arguments producing the physical data for these theorems, including Fourier estimates, BPST exclusion, rank and determinant comparisons, are mathematical proofs in this document and the audit. They are outside the Lean elaboration. The Lean proofs use the stated hypotheses about operators, with no declaration of a physical construction as an axiom.
