# Actual full eight-link C15 pressure via centered conditional Schur transfer

Scope: same native tag-free AP N6→2, betaW=8, m=−1/2592,b=1, original flat-intracell Q; exact earlier six open D=A∪B∪C, plus two x3-reflection mate edges G1=((3,3,3,4),3), G2=((3,3,3,1),3). Both are now full SU2 simultaneously, other 1720 physical intercell fields remain fixed I. All interactions and original oriented positive Pfaffian are retained; see exact native 198 RHS and physical edge/face certificate in [the pinned 198-RHS endpoint packet](../c15-native-reflection-breaking-transport/), and old six pressure d>6.26967e−8 in the prior native six-open proof. This is not the two restricted cap proof and is not transported to the 1728-link ambient law, measured Kbar, or .003 varying-Q cap.

Let B_DG(a,g)=Q_o L(a,g)^{-1}Q_o*, B_D(a)=B_DG(a,I), B_G(g)=B_DG(I,g), B0=B_DG(I,I). Write M=B_DG−B_D−B_G+B0 for the genuine centered **mixed** change. Let P project on all odd Clifford monomials except γ3, in the original orthogonal Clifford basis. Exact domain/pointwise facts:
1. Every D-only a is fixed by x3 reflection (all its link directions are 1 and x3=0 or3). Spin action on a reflection reverses precisely the corresponding gamma via conjugation by γ5γμ, so D-only has no γ3-containing Clifford coefficient. Its odd energy is unchanged by P, and U_D=0.
2. Every G-only g is fixed by x1,x2 reflections (fixed transverse coordinates x1=x2=3, both link directions are 3). x0 reflection t↦−t on AP native spinor moves the negative seam from positive edge t=5 to positive edge t=0; exact site sign η(0)=−1, η(1..5)=+1 restores the original seam by multiplying the crossing signs at 0 and5. This sign is compatible with the genuine Q map because within-cell transports change by the endpoint and the coarse site scalar signs, and the two coarse signs cancel on B at the fixed mark. G-links time t=3 are unchanged. Thus G-only B commutes with the three spin conjugations reversing γ0, γ1,γ2, and its **only possible** odd Clifford grade is γ3. In particular P(B_G−B0)_odd=0 and U_G=U0=0.
3. Actual joint ν normalized over the full G angles has RN in [1/R,R] vs product reference ρD×ρG with R<1.18, by literal coupling det (native endpoint data), and ρG has RN<1.07 to product of isolated G1/G2 (each actual e^(48g0) plus true lifted Pf). There is no assumption of independent variables under ν.

Natural scalar component: let T=tr S_scalar and regard 2T as a vector in L²(ν) modulo functions of g. Its squared quotient norm is 4 Eν Varν(T|g)≤4 Varν(T). The connected estimator on this quotient exactly removes the scalar part of B_G−B0, independently of its magnitude and independent of whether ν factors. Also P removes that isolated increment from the odd energy. Under product reference the old D quotient norm plus projected odd norm squared equals the true six-open Δ, since U_D=0 and D is independent of reference g. RN lower multiplies that squared norm by at least 1/R, without changing the vector subspace of functions of g. Applying triangle inequality to M in this direct sum costs at most sqrt(5/4)*||M||_{L² nuclear}: half trace times nuclear for 2T, and Frobenius projection ≤ nuclear for the odd component. Since both isolated pseudoscalars vanish, directly |U|≤||M||_1/4. Therefore for ε≥||M||_{L² nuclear},
```
Δ_ν >= [sqrt(d/R) - sqrt(5/4)*ε]_+² - ε²/4.
```
This is the true ambient-of-this-eight same-normalizer pressure, not an addition of conditional curvatures. Exact reflection of the full eight domain does imply E U=0, but the inequality needs only Var U≤E U².

Actual native ε: in each compressed Wilson block, G response is −H W F; gamma5-Hermiticity matches left H to F* with isometric signs. Let n=||F_G||_F≤.01382, dw=||F_G|D−F_G||_{L4(ρD)} bounded by saved seven_gate.py actual old split Neumann, Kdiff≤.0248²*2/(1−2*.309), and k=.276+Kdiff<.28. With X=2 max_i sqrt(1−g_i0²), h=X/(1−kX), both W_G|D and W_G norm ≤h; exact resolvent difference is bounded by h² Kdiff. Thus
```
||M||_1 ≤ [(2n*||dF||+||dF||²)*h] + n² Kdiff*h².
```
Independent product reference decouples exact D and G weights in the norm; Hölder in D and the separately certified G-comparison/normalized RN yield
```
ε ≤ sqrt(1.07*R) [(2 n dw + dw²) sqrt(E_product h²) 
                       + n² Kdiff sqrt(E_product h⁴)].
```
Here each product new leg is the genuine positive isolated W/Pf and the saved script bounds both angular moments by outward positive radial Haar series with the proven isolated Pf spread <1.13. Both terms are needed; ignoring the K drift would not be the same law.

Directed rational replay gives ε<2.597e−5, RMS U<6.5e−6, and the fully unrestricted eight-link Δ>4.0786e−8. Unlike caps, this pays **all** angular mass of both new nonreflection directions. The remaining 1720 frozen links and varying-Q physical distribution are not covered; the exact cancellation mechanism applies only when the isolated blocks retain complementary physical Clifford supports. No new solver, GPU job, or samples.

Replay `python3 -I -B -W error native/full_gate.py`, keeping seven_gate.py beside it (frozen SHA of earlier full-source scalar gate). Underlying source and native endpoint evidence are immutable in the two paths cited above, with their exact checker/proof dependencies.
