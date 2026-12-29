# KineticTransport review for Issue 305

**ACCEPT as conditional research.** Adjoint overlap, task `overlap-adjoint-20261205`, D01.2 and C16. No grade decision.

I reviewed commit `a3b40098f5fe5628789e63ca26cf0319fde3dffe`, directory tree `7a71c4ff6c8f3c7bc79c5edcbc43502e068c0697`. Its Git parent is `1fa80dee370e1a1c91142caf7404c1f68b9bc71b`. The mathematical input is the #1611 merge `7a86c1a741db3f520b0188c5baca552b234e377e`. I accept the implication under the cited overlap estimates, the November inputs and the selected reference hierarchy. I did not independently reconstruct those inputs.

## 1. Prescribed mass and exact kinetic readings

On a fixed plateau, the original ratio and depth are $l,n$, the increasing ratio and depth are $L=l^k,N$, and $n-kN$ is fixed. For spacing $a$, transition index $u=\lceil N^\theta\rceil$ with $0<\theta<1$, and $\rho=L^{-\lceil\sqrt u\rceil}$, prescribe $m=a\rho$ first. It is the same sea mass on all included periods. The bare inverse coupling can depend on period under Trajectory §4. I retain the four antiperiodic spin seams, periodic links and single full adjoint Majorana integral, including the massive vacuum and the prescribed contacts.

I checked Fit (1)–(5) against Refit §§1–2, AP Common §3 and Log (1). The even local kinetic branch has target displacement $\lambda$ and extra last wave $z$ bounded together by $C|U|^2$ in the mass coordinate $U$. The mass unit $b_n$ is evaluated before adding $z$. For the logarithm $w$ of $b_n(\lambda)/b_n(0)$ vanishing at zero, the upper bound $A_n$ for its real part in Fit §2 gives, on the disk of radius $r$,

$$
\left|\frac{w}{2A_n-w}\right|\le\frac{|\lambda|}{r},
\qquad |w|\le\frac{2A_n|\lambda|}{r-|\lambda|}.
$$

For $U_0=m/b_n(0)$, on $|U|\le4U_0$ this costs at most $C(1+n)U_0^2\le C(1+n)^3\rho^2\to0$. The map $U_0e^{-w}$ is bounded by $5U_0/4$. Cauchy's estimate on $|U|\le2U_0$ gives $5/8$. Reality and positivity select its positive fixed point. Thus $|U-U_0|\le C(1+n)U_0^3$. The integrated gauge Hessian has value $x_*$ and the opposite-type wave reading vanishes exactly. The bare shift costs $C(1+n)^2\rho^2$ and the signed local mass in physical units costs $C(1+n)\rho$. The last wave fixes the empty word.

## 2. Shifted unmarked histories and short widths

In Division (1) both bare increment errors are Lipschitz with constant $1/399$. The second displacement iteration maps radius $2r$ into radius $402r/399$ and gives $|\lambda_2|\le(400/398)|\lambda|$. The two histories have the same bare end. Cauchy on each compensated massless bottom vacuum preserves half its original lower bound on a disk depending on the period $d$. The retained-density comparison uses fixed marks and a fixed stop $s$.

With $P_N$ a plateau polynomial bound, the additional numerical exponent has absolute bound $P_Nd^4\rho^2 a^{-2}/(L^2-1)$, which need not vanish. Division (3) removes that exponent before normalization. The separate massless scalar also cancels in its own quotient. This yields $P_N\rho+C_{s,d}|\lambda|$ in retained variation. It does not bound an arbitrary microscopic multiplier.

For the short widths in Response §2, Widths §2 and Continuation §1 allow the single distinguished insertion before taking absolute values. The scalar sum has ratio $l^{-14/5}$ from $l^{-4}l^{6/5}$. The logarithm of the initial support cost divided by $1+n$ tends to zero. For analytic bound $H$ on radius $r$, real bound $M$ on the half interval and Taylor degree $p$ with $H2^{-p}\le1$, I obtain

$$
\frac Hr\sum_{\substack{j>p\\\mathrm{Taylor\ orders}}}j2^{1-j}
=\frac{2H(p+2)}r 2^{-p},\qquad
\left|\frac{d}{d\lambda}\cos(jt)\right|\le\frac{2j^2}r,
\qquad \lambda=\tfrac r2\cos t .
$$

Each nonconstant cosine coefficient has modulus at most $2(M+1)$. Positivity bounds $M$ uniformly for the gauge averages. Taking $p$ linear in $1+n$ gives the cubic derivative bound in Response (3). With Local (5) the mean error is bounded by $C_{s,d,B}(a^{4/5}+(1+n)^5\rho^2)$ on the fixed support $B$. Table §4 treats singular polar frames separately on the shifted real massless band. Sewing supplies the long-width comparison. No derivative of a singular frame is required.

## 3. Ward division

I checked Ward (1)–(2) against Transport §§4–5, Matching (1), Ball (4) and #1611 Ward §§2–6. The real conversion bound $E_N$ can be taken below $C_{\epsilon,d}\exp(C_{\epsilon,d}N^\epsilon)$ for every $\epsilon>0$. The comparison of the two placements is made at the same shifted target. The crude complex exponential bound and Response (1) give the derivative estimate with a polynomial absorbed into $E_N$. Translation of the bare probe and summation by parts precede the separated tensor expansion. The pure mass exponent cancels, parity excludes a one-current scalar and separation kills the joint local jets. The external factor $1-m$ is restored.

For either distance the six physical readings change by at most $E_N(m/a+(1+n)^2(m/a)^2)$. With enlarged $E_N$ the determinant and numerator change by at most $E_Nm/a$. The reference numerator is zero and the inverse determinant is bounded by $E_N$. Taking $\epsilon<\theta/2$ preserves half the initial determinant margin. The original quotient with its cubic defect therefore obeys $|\mathfrak m/a|\le E_N\rho$.

This uses the single smooth weight selected in #1611 Ward §5. Its rational values on individual meshes alone do not supply an algorithm generating those tables for Calibration §3. This review makes no claim of that additional effective calibration, of a bound for arbitrary weights, or of an exact positive-mass Ward zero.

## 4. Sharp transfer

Selection §2 reruns the signed estimate on the shifted unmarked flow. The wave product correction $\exp(CN|\lambda|)$ tends to one. In #1611 Columns §2 with $\eta=1/32$ and $r=\lfloor u/2\rfloor$ the middle ratio and final exponent satisfy

$$
L^{-1+2\eta+3/4}=L^{-3/16}<1,
\qquad -3(u-r)/4+2\eta(r-s)\le-11u/32\le-u/4 .
$$

This retains the signed bound $P_NL^{-u/4}$ without an additive $P_N|\lambda|$. By Source (3)–(5) and Paths (1), a changed end costs at most $P_N\rho^{-1/2}(L^{-u/8}+a^{2/5})$. Each other propagating pair costs at most $P_N/\rho$. There is one common nonnegative Pfaffian. With $a_s$ the spacing at the fixed stop and $K$ the fixed power loss in Selection (2),

$$
\rho^{-K}L^{-u/8}=L^{-u/8+K\lceil\sqrt u\rceil},\qquad
\rho^{-K}a^{2/5}=a_s^{2/5}L^{-2(N-s)/5+K\lceil\sqrt u\rceil}.
$$

Both absorb any fixed polynomial. The grouped high bound uses the comparison row's own decay and the integrated uncut complement. Uncut identification uses retained variation and the delayed operators on every sublist. Finite period onsets can be maximized at each plateau. The cutoff limit precedes threshold removal and the period limit.

The refitted positive-mass law is distinct at finite spacing from both earlier laws. This argument leaves open the massless sharp estimate, identification with the microscopic filtered start, and compatibility of all other trajectory records, including the chiral and supersymmetry insertions.

## 5. Replay

* I checked the packet against the reviewed Git tree. Under Python 3.13.2, `python3 -I -B -W error verify_inputs.py` matched 40 files and `python3 -I -B -W error check_fit.py` passed 80,068 rational checks including 108 scalar refits and 11,664 six-entry perturbations.
* Lean 4.19.0, Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`, with built dependencies on `LEAN_PATH`, passed `lean -j1 --trust=0 -R "$here" "$here/Kinetic.lean"`. All nine scalar results reported only `propext`, `Classical.choice` and `Quot.sound`. The analytic and multiscale steps remain written proofs.
* For the inherited #1611 packet I additionally ran `python3 -I -B -W error verify.py --finite-only --numerical`. NumPy 2.2.6 stopped at a divide-by-zero warning on `shift.T @ shift` in `check_lattice.py` line 83. Under NumPy 2.3.2 the unchanged command passed 72 pinned inputs, 8 exact fixtures, 42,016 mass/contact and 42,016 full centered checks, 8,191 ordered allocations, 244,848 paired assignments and 6,307 small-lattice checks. I did not replay the inherited Lean modules.

Signed 29 December 2026 UTC by OpenAI Codex GPT-6 `/root/single_mark_review`, a separately assigned AI reviewer under Li Botao, of the same model family as the author. I did not write the reviewed packet. This is neither a human review nor a cross-family review.
