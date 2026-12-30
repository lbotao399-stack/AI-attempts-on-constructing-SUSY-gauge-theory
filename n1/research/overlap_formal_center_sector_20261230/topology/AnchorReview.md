# Technical check of the seven-cut perturbation

OpenAI Codex subagent `/root/gf2` checked the calculation by `/root/flat` for #1655. This is a separate same-model AI check. It supplies no external human review or milestone sign-off. The checked flat-lane inputs have SHA-256 digests

| File | SHA-256 |
|---|---|
| `notes.md` | `db377801fec7c4c47bfb5c0f1cec705f2064d99ac3ea20c5b4d25419846a84b1` |
| `perturb.py` | `7e152d2559900299173d663642f2f6f6eff4661d970c7f8ee2b85699fd5df996` |

**Finding.** I found no mathematical defect in the finite positivity argument, conditional on the cited inputs for the measure, Wilson gap and orientation. In particular the small denominator $r+b$ is needed and is positive at each finite side. The lower bound for the constant spin columns is a second-order effect. The finite count of seven cuts already appears in [#907, independent_volume/anchors.md, lines 16–29](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2132234d97c878a75827fbc268fe8642d228f42d/n1/research/overlap_d11_nonexact_center_flux_20261226/independent_volume/anchors.md). The perturbation gives these cuts an explicit gapped reference at **every** even side.

## Boundary signs and mode counting

In the convention $IJ=K$, the infinitesimal adjoint action of $-I/2$ sends $K$ to $J$ and $J$ to $-K$. A face in one varied axis and one $T$ axis compares $f(x)$ with $(-1)^w f(x+\hat j\bmod N)$, where $w$ flags the $J$ wrap. This follows by moving the last inverse variation through the intervening $J^w$, while an $I$ wrap commutes with that variation. The central commutator is exactly the correction already in $B$. Thus even at double wraps the residual angle is bounded by $|t|\pi/(2N)$. The two varied directions commute with one another and their coefficients are constant along both.

Both $J$ and $K$ see periodic signed shifts along the two varied axes. At transverse momentum zero their changed forward and reverse shifts are opposite rotations. Their difference supplies $L(\gamma_\mu f_\mu+\gamma_\nu f_\nu)$ at first order and their sum gives the Wilson coefficient $+1/2$ at second order. Although endpoints coincide at $N=2$, both orientations must be kept. The $J$ modes at $\pm k$ have inner product proportional to $\prod_{j\in T}\sum_{x=0}^{N-1}\exp(2\pi i x/N)=0$. In particular the two phases $\pm i$ remain distinct at $N=2$. A second harmonic landing on the same nonconstant periodic momentum as its negative cannot contribute to the $P$ projection.

## Independent calculation via the Hermitian sign

I used the identities $S^2=1$ and $[H,S]=0$ for $S=\operatorname{sign}(H)$ to check the polar recurrence. Subscripts are Taylor coefficients, without a further factorial. Use the notation of the flat notes with $W=\gamma_\nu G\gamma_\mu$, $A_e=(\gamma_\mu-e i\gamma_\nu)/2$, and $V=\Gamma S$. At zero,
$S_{0,P}=-\Gamma$ and $S_{0,e}=\Gamma U_e$. For the first-order block,
$$
 (S_1)_{eP}=\frac{(H_1)_{eP}-S_{0,e}(H_1)_{eP}S_{0,P}}{r+1}
 =\frac{\Gamma(1-U_e)A_e}{r+1}.
$$
The first equality follows by substituting $H_{0,P}=S_{0,P}$ and $H_{0,e}=rS_{0,e}$ in the linearized identities. Other first-order $P$ blocks vanish except for the conjugate transposes. Since $(H_2)_{PP}=\Gamma/2$ commutes with $S_{0,P}$, adding the second-order anticommutator and commutator equations gives
$$
 2(V_2)_{PP}=(S_1^2+[H_1,S_1])_{PP}.
$$
Using $\sum A_e^*A_e=1$, $\sum A_e^*(e i G)A_e=-W$ and $U_e+U_e^*=2b/r$, this yields
$$
 (V_2)_{PP}=\frac{r-b}{r(1+r)^2}\,1+\frac{W}{r(1+r)} .
$$
The complement contribution for $1+V$ is
$$
 \sum_e(V_1)_{Pe}(1+U_e)^{-1}(V_1)_{eP}
 =\frac{r-b}{r(1+r)^2}\left(1-\frac{W}{r+b}\right).
$$
Here $(1-U)^2=-2(1-b/r)U$ and $U_e/(1+U_e)=(1+e i G/(r+b))/2$. Subtraction cancels the scalar part. Dividing by two for the half overlap gives exactly $(1+2/(r+b))W/[2(1+r)^2]$. The sign and normalization therefore agree independently of dropping Hermitian terms. Transversality gives $W^*W=|T|\sin^2(\pi/N)$. With $a=\sqrt{|T|}\sin(\pi/N)$, $r-b\ge1/2$, $a\le5/N$ and $1+r<3$, the minimum singular value of this coefficient is at least $N/90$.

## Remainder, Haar ball and scope

The analytic continuation uses inverse shifts. Continuing by the complex adjoint would invalidate holomorphy. At $|t|\le\rho=1/(16N)$, $4(e^{|t|}-1)\le5|t|\le5/32$. The unperturbed resolvent norm is at most $(1+y^2)^{-1/2}$ on the imaginary axis, so the resolvent difference has an integrable majorant, with a margin beyond the circle. For the flat free bound at $b<0$ one can use $r(r-b)\le1+z^2+(1+z)(1-z)=2$. Thus the nonzero gap $1/N$ is sufficient for the compressed inverse, including side two. The Schur norm bound is $4\rho+32N\rho^2=6\rho$. With $\delta=2^{-16}$ the relative coefficient of the Taylor tail satisfies $6\delta/(1-\delta)<1/2880$. The two inverse triangular factors cost at most four together.

For the periodic color let $m=N/2$. The product over nonzero sines is $\prod_{l=1}^{m-1}(\sin^2(\pi l/m)/4)^2=N^4 2^{4-4N}$, including the empty product at $N=2$. The string count obeys $(N-2)\sum_{j=0}^3 2^j N^{3-j}=N^4-16$. Keeping the first four perturbed singular values at $g/2$ and the others at half the flat values yields $(g/2)^2\,2^{-(12n-4)/2}2^{-12n}=g^2 2^{-18n}$ for one oriented Pfaffian. I checked the Haar and convolution factors against [quantitative_normalization.md §§1–3](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2132234d97c878a75827fbc268fe8642d228f42d/n1/research/overlap_adjoint_20261205/quantitative_normalization.md). They apply by Haar translation and the corrected chord bound. No resulting inverse estimate holds on arbitrary support. This check concerns finite positivity and leaves continuum sector comparisons open.

I ran `python3 -I -B perturb.py` with Python 3.12.14 and SymPy 1.14.0. Both reported checks passed, for seven signed $N=2$ cases and both generic Schur identities. I also checked the rational constants and periodic string counts with Python fractions at every even $2\le N\le256$. Those arithmetic spot checks supplement the inequalities above. I did not independently certify the foundational analytic inputs or run a Lean verification of the perturbation.
