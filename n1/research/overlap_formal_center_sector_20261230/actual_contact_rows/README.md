# Moving equation rows and the full contact subtraction

[Issue 1655](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1655) · [D11 predecessor 907](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/907) · [maintainer's port 1639](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1639)

Human operator Renko6626. Task `overlap-formal-center-sector-20261230`, route `adjoint_overlap`. This is a standalone supplier on `local-1655-actual-contact-rows`, one new sibling of `actual_pf_client`, based at `2132234d97c878a75827fbc268fe8642d228f42d`. See [Build.md](Build.md) for exact dependencies, verification and the separate status of the direct import path. [Independent.md](Independent.md) gives a second derivation by odd translation. [Review.md](Review.md) records adversarial checks and limits.

## What is being differentiated

At one fixed fine gauge field use equal positive even sides $N$, all four negative fermion wrap signs, the SU(2) adjoint, $12N^4$ ordered Majorana coordinates, Wilson mass one and the **half** overlap
$$
 D=(1+\Gamma\,\mathrm{sign}(H_W))/2,\qquad D_m=m1+(1-m)D,\qquad A_m=CD_m.
$$
The charge $C=-K\Gamma$ includes the symmetric color pairing of the port. It is skew and has inverse $-C$ in these coordinates. The one positive-exponent Berezin integral extracts the increasing field word, with $\operatorname{Pf}(C)=+1$ on the stated sides. In a different color basis transport the charge by congruence and every row by the same basis change. All transposes are bilinear, including for complex test rows.

Use [#907 F, (14) and (16)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2132234d97c878a75827fbc268fe8642d228f42d/n1/research/overlap_d11_nonexact_center_flux_20261226/sources.md#L93-L104) with [the complete prescription at lines 176–220](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2132234d97c878a75827fbc268fe8642d228f42d/n1/research/overlap_d11_nonexact_center_flux_20261226/sources.md#L176-L220). The caller supplies the undilated row lists $V,W$ in order. For the clover and polar readings each already includes $a^2h_{I,p}(x)\otimes f(ax)$ and the port pullback. Set $u=a^{-1/2},v=\sqrt a$ so $uv=1$. Then
$$
 F=uV,\quad O=vW,\quad X=FC^{-1},\quad E_m=FD_m=XA_m,\quad
 H_m=FD_m C^{-1}F^T=XE_m^T,\quad M=XO^T=VC^{-1}W^T .
$$
For left odd sources in equation-then-ordinary order, the input is
$$
 \mathcal Z_m=e^{-\xi^T H_m\xi/2}
 [\lambda_{\rm top}]\exp\bigl(\lambda^T A_m\lambda/2+
 \xi^T E_m\lambda+\eta^T O\lambda\bigr).
$$
The subtraction removes the entire equation-equation block. Physical source order differs from field order in total degree $b$ by $(-1)^{\binom b2}$. No inverse $D_m^{-1}$, fieldwise division or limit from positive mass occurs in the proof.

## Proved finite identities

**Moving rows.** [Physical.lean](Physical.lean) (`physical_eq`) identifies the literal input above with an operator recursion on the columns of the preceding client. In [Contacts.lean](Contacts.lean) the equation letter associated to $x$ acts by creation of $xA_m$ minus contraction by $x$. Moving the contraction to the left until it dies on top extraction gives exactly the partial matching program [Normal.lean](Normal.lean). Moving through the ordinary letters instead and using the positive exponential annihilation identity gives
$$
 \mathcal Z_m=\exp(\xi^T M\eta)\,\mathcal Z_{{\rm ord},m}
$$
coefficient by coefficient. The last equation is handled first internally. All external lists use input order. `lastDet` computes the determinant by signed last-row expansion. It is a recursion, with no dependency on a library determinant identification.

**All mass coefficients.** Each mixed pairing leaves $r=\ell-k$ ordinary rows. For $2d=12N^4-r$ let $L_j$ be the previous supplier's signed field-order weights on that remainder. [AllOrders.lean](AllOrders.lean) gives the explicit polynomial `fullP`. For each legal remainder the contribution before mixed contractions and source conversion is
$$
 P(m)=\sum_{j=0}^d L_jm^j(1-m)^{d-j},\qquad
 [m^s]P=\sum_{j=0}^{\min(s,d)}(-1)^{s-j}\binom{d-j}{s-j} L_j .
$$
The latter also equals the earlier `mass p (unitAt s)`. Illegal remainder sizes or parity vanish. One must not truncate at $k+\ell>12N^4$ because of the contact terms.

**First derivative.** [Moving.lean](Moving.lean) proves the contact product rule over an explicit coefficient interface on Lean 4.19 and 4.32. [Derivative.lean](Derivative.lean) differentiates raw surviving equations one at a time with slope $X(C-CD)$, as well as the mass pencil. Each removed equation pair is instead differentiated through $H'_0=F(1-D)C^{-1}F^T$. The two procedures agree with leaving the entire mixed factor fixed and inserting $L_1-dL_0$ in each ordinary remainder. When $d=0$ use $L_1=0$. [Jets.lean](Jets.lean) uses actual complex polynomials for this calculus, including uniqueness and expansion about every $m=z$. The equality `coefficient_eq` relates the full expanded derivative to `fullP.coeff 1`.

**Balanced and saturated readings.** With $k=\ell$, the ordered coefficient is
$(-1)^{\binom k2}\det(M)\,p_m$.
Its linear coefficient has precisely the same minor times $[m]p_m$. At an odd label A09 supplies $p_0=0$ and hence the balanced constant vanishes. [Concrete.lean](Concrete.lean) (`actual_odd`) takes the zero as input. Its conclusion is undivided, allowing also $[m]p_m=0$. The comparison in F only divides **after** integration by the sector's nonzero $[m]Z_{B,m}$. A saturated ordinary excess at zero mass is read directly and can survive even when the vacuum vanishes. [Kernel.lean](Kernel.lean) proves the constant requires at least $q$ surplus slots and the first coefficient requires at least $q-2$ when $q$ literal zero rows are present. For arbitrary kernel subspaces these counting tests require adapted coordinates, with simultaneous row and orientation transport. The main polynomial identities require no such adaptation.

## Where (20) and (21) enter

[The original estimates](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2132234d97c878a75827fbc268fe8642d228f42d/n1/research/overlap_d11_nonexact_center_flux_20261226/sources.md#L308-L392) concern particular tags, geometry, and integrals. [Bands.lean](Bands.lean) proves two finite steps.

* Given grouped **field-order** ordinary coefficients, `split_lists` retains the whole mixed exponential and partitions the remainder by multisets. Convert the source-order $(-a)^j$ in F for $2j$ rows by $(-1)^j$ before using this input. The empty list and every all-zero list are low. A list containing a zero and a value above $w$ is discarded as one list, with its zero slot still present. No kernel is projected out of the theory.
* With $u_i\ge0$ squared weights of the undilated row in singular directions, $\sum_{\sigma_i\le t}u_i\le P$, $\sum_i u_i\le Q$, `high_column` proves $\sum_{\sigma_i>w}a u_i/\sigma_i\le aP/w+aQ/t$. Insert (21) with $P=C_K^2\delta^2$, $Q=C_K^2$ on the stated good event. The projection estimate, event control, spectral decomposition, determinant estimates, integrated relative bound (20), and absolute low-list control are not proved here.

## Regression witnesses and limits

[contact_checks.py](contact_checks.py) compares direct Grassmann multiplication with independent complementary Pfaffians and mixed determinants on 4,096 subsets. A two-zero-slot algebraic fixture has balanced $[m]$ coefficients $4a^4/5$ and $-4a^8/5$. Freezing the force loses the first and freezing the subtraction loses the second. On an actual $N=2$ projectively flat cut with four exact zero slots the corresponding $[m^2]$ values are $a^4p_{\rm rest}(0)$ and $-a^8p_{\rm rest}(0)$ with the other 184 slots retained. This tests arbitrary projected rows. The prescribed clover and polar tags vanish at that corrected flat field. No gauge realization is asserted for the auxiliary fixtures.

All matrices here are pointwise, at fixed links and fixed profile data. Neither arbitrary varying profiles nor derivatives of tag selections at rank loss are inferred. This lane does not prove the Wilson support hypothesis, a Pauli-frame transfer, gauge-integrated positivity, physical mass calibration, uniform estimates, continuum or volume limits, equality between external sectors, or supersymmetry. Original Haar weights, the four AP seams, flux sectors and the untwisted vacuum are unchanged. No shared file, ownership, milestone or remote update accompanies this handoff.
