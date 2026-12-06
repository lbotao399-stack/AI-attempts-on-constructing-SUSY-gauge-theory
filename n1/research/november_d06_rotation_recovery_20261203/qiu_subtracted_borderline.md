# Conditional four-dimensional borderline angular rigidity

Issue #300 D06 / PR #303 input f47c0110bb300c107dd35aa519d5fcbd4223c428; human Renko6626, native Astra fresh_scope_audit and parent, independent proof_audit. No Codex. This resolves the **conditional** analytic borderline left open in qiu_d4_angular_audit.md, not the actual Wilson-Majorana reflection/continuum supplier. It is a continuum momentum-function statement, not a finite-torus identity or a result about contact distributions supported at momentum zero.

## 1. Hypotheses and theorem

Let C(p) be continuous real and signed-permutation invariant on R^4 minus the origin, with uniform exterior growth C(p)=O(|p|²(1+log(2+|p|))^r), r>=0 (absolute value). Suppose its restriction to each axial normal line, with every fixed transverse vector, has a positive twice-subtracted Stieltjes representation in Z>0:
```
S(Z)=a+b(Z-1)+(Z-1)^2 int nu(ds)/[(Z+s)(1+s)^2],
nu>=0, s>=0, int (1+s)^-3 nu(ds)<infinity.
```
The line means C(sqrt(Z)n+k), k perpendicular n. Assume also that each coordinate-plane rotation of a fixed p has only constant and cos(4theta) angular dependence, with theta measured from a coordinate axis. This latter premise, B1, follows conditionally from the full axial AND diagonal line hypotheses by the analytic log-radius argument of qiu_d4_angular_audit.md (growth exponent 2). Here we isolate the remaining borderline elimination, requiring only the following **additional** diagonal spectral lines once B1 holds: n=(e1-e2)/sqrt(2), k=v(e1+e2)/sqrt(2), all other components zero, v real. The same twice-subtracted positive representation is required on each of these lines.

Then C(p) is radial for p!=0. In particular, with all the line and exterior hypotheses of the cited prior conditional angular argument, the borderline C=O(p² log^r p) also has no nonzero angular harmonic. No claim is made that the physical W-M scalar C satisfies those hypotheses.

## 2. Exact classification on one squared-radius simplex

Write x_i=p_i², P=sum_i x_i>0, and e_j for the elementary symmetric polynomials in x_1,...,x_4. Let C_P(x) be C on the simplex. For a pair x_i,x_j of fixed sum, cos(4theta)=1-8 x_i x_j/(x_i+x_j)^2. Thus B1 means affine dependence on their pair product, hence quadratic or lower in the transferred coordinate. With x4=P-x1-x2-x3, on any sufficiently small rectangular box interior to the simplex, C_P is separately degree <=2 in each of x1,x2,x3. Tensor interpolation at three distinct nodes per coordinate implies it equals a polynomial of total degree <=6 there. On overlapping open boxes the polynomials coincide by polynomial uniqueness; the connected open simplex is covered by chains of such boxes, yielding a single polynomial. Continuity extends to the boundary (P>0). Lift the polynomial to four variables ignoring x4 and average over permutations. On the simplex this preserves C_P and degree <=6. The symmetric-polynomial theorem, with weighted degree deg e_j=j and e1=P, gives the list
```
1, e2, e3, e4, e2², e2e3, e2³, e3², e2e4.
```
Fix spectators x3,x4, set t=x3+x4, u=x3 x4, w=x1 x2. Then
```
e2 = w+(P-t)t+u,  e3 = t w+(P-t)u,  e4 = u w.
```
The w³ coefficient is the e2³ coefficient and must vanish. The w² coefficient then has form A+B t+D t²+E u and vanishes on the open spectator set 0<t<P, 0<u<t²/4, forcing all four coefficients zero. Hence
```
C_P(x)=c0(P)+c2(P)e2+c3(P)e3+c4(P)e4.                  (1)
```
Taking k=1,2,3,4 nonzero equal coordinates x_i=P/k and the rest zero gives a triangular linear system with diagonal (P/k)^k for k>=2. The exterior bound therefore implies c0=O(P log^r P), c_j=O(P^(1-j)log^r P), j=2,3,4, as P->infinity. Continuity on P>0 follows by the same system.

## 3. Positive-axis holomorphy and cut measures

The axial line with squared spectator roster y=(y1,y2,y3), T=sum y, uses P=Z+T, and e_j(x) along the line is
```
E_j^y(P)=e_j(y)+(P-T)e_(j-1)(y).
```
Take j-1 positive equal spectators t, remaining zero. Higher e_k vanish identically, and E_j=t^(j-1)(P-(j-1)t). Starting with c0 as the zero-spectator axis, solve (1) recursively for c_j at this roster, dividing by E_j. For each t this gives holomorphy on the slit plane with cut P<=T (T=(j-1)t), using lower c_i already extended. Different t yield the same function for P>max T by (1); identity theorem patches as t decreases to zero. Hence all c_j holomorphic off (-infinity,0] and real for positive P. This ordering is essential: a shifted axial line initially has cut P<=T, not P<=0. Now for each fixed roster its full line equals the right side of (1) by analytic continuation, hence extends across all positive P. Stieltjes inversion shows its shifted positive spectral measure is supported on P<=0 (including possible atom at zero), since it has no discontinuity or pole at positive P. Rebasing the two subtractions at any positive point such as T>0 is permitted with the same nonnegative measure, because the kernel differs from the original by an affine function and the weight^-3 integrability remains.

For clarity use s=-P_cut>=0, and denote the cut measure of c_j by mu_j(ds), from -Im/π of the upper half-plane boundary. Locally on the cut these are signed Radon measures: the local Cauchy kernel has this boundary distribution, the remote tail is analytic, and multiplication by real rational analytic factors on a compact cut segment multiplies the measure by their real boundary values. This follows by the distribution boundary limit of the Cauchy transform (or direct test-function Stieltjes inversion). Division by P-T is nonsingular on the cut. Polynomial affine contacts carry no measure. Thus for each axial roster the positive shifted line measure equals
```
nu_y = mu0 + sum_j E_j^y(-s) mu_j                      (2)
```
on compact cut segments. In particular for roster with j-1 equal L and other entries zero, E_k=0 for k>j, E_j(-s)=L^(j-1)(-s-(j-1)L). Terms k<j have O(L^k) uniformly for compact s. For any nonnegative compactly supported continuous test in s>=0 (using the distribution interpretation at zero), divide the positivity inequality (2) by L^j and let L->infinity; it gives -(j-1) mu_j(test)>=0. Hence mu_j<=0 separately for j=2,3,4.

## 4. The decay eliminates j=3,4 with only axial data

A precise dispersion argument is needed to rule out analytic contact remainders, not just cut measures. Induct over j=2,3,4. In the chosen t-roster subtract c0 and the already treated lower E_i c_i from F_y(P) to obtain G(P). This has a twice-subtracted signed representation with signed cut measure rho of weight^-3: c0 has it by hypothesis, and a lower c_i with unsubtracted measure of weight^-1 multiplied by an affine E_i also has it with measure E_i(-s) mu_i (the two subtraction constants account for the affine terms). Equivalently compare differences at two positive points; the affine-multiplied Cauchy kernel differences are integrable against this measure. By (1) and the positive-axis holomorphy G(T)=0 at T=(j-1)t>0. Rebase at T:
```
G(P)=b(P-T)+(P-T)^2 int rho(ds)/[(P+s)(T+s)^2].
```
Divide by t^(j-1)(P-T), using the removable root. The exact identity
```
(P-T)/[(P+s)(T+s)^2]
 = -[1/(P+s)-1/(T+s)]/(T+s)
```
gives
```
c_j(P)=b/t^(j-1)+int [1/(P+s)-1/(T+s)] mu_j(ds),
mu_j=-rho/[t^(j-1)(T+s)].
```
This is once-subtracted, with weight^-2 integrability, and its measure is the boundary measure in (2). Since mu_j<=0, the integral is nonnegative and monotone for P>=T. The UV bound c_j(P)->0 then implies by monotone convergence int |mu_j|/(T+s)<infinity and cancellation of the constant:
```
c_j(P)=int mu_j(ds)/(P+s).
```
This completes the induction, including the representation used to subtract lower levels. For j=3,4 the UV rate is o(1/P). But P|c_j(P)|=int P/(P+s)|mu_j|(ds) increases to the total measure by monotone convergence, so mu3=mu4=0 and c3=c4=0.

## 5. One remaining diagonal family

The only remaining anisotropy is c2(P)e2. Use n=(e1-e2)/sqrt(2) and k=v(e1+e2)/sqrt(2) (no extra spectators), L=v². Along the line P=Z+L, e2=(Z-L)^2/4=(P-2L)^2/4. Its positive cut measure, in s>=0, is
```
nu_diag = mu0 + ((s+2L)^2/4) mu2.
```
Divide positivity on a compact s test by L² and let L->infinity; mu2>=0. Combined with axial mu2<=0, it vanishes; the unsubtracted representation makes c2=0. This proves radiality.

With full transverse diagonal lines there is also a simpler descending cut argument: at each j=4,3,2 take j-2 equal extra spectators L and the same diagonal-plane spectator v²=L. Then the highest e_j=L^(j-2)(P-jL)^2/4, leading +(j²/4)L^j on compact cut, whereas axial leading is -(j-1)L^j. Higher terms vanish or have already been removed; the two signs kill mu_j. Comparing rebased twice-subtracted lines leaves affine differences; recursive division by the positive removable root leaves constant c_j, killed by UV evaluation. The induction in §4 is preferred because it needs only one diagonal family after B1.

## 6. Sharpness of the last diagonal sign input

For M,d,lambda>0 and B>=3lambda/8, the auxiliary continuum function C=d/(P+M)+B P-lambda e2/(P+M) is nonnegative since e2<=3P²/8. It has B1 and O(P) growth, and is not radial. Along every axial line the only pole, at P=-M, has positive residue d-lambda[e2(y)-(M+T)T]>=d; polynomial division leaves an affine subtraction. Indeed e2(y)<=T²/2. Thus it satisfies all axial twice-subtracted spectral hypotheses. On the diagonal family in §5 the residue is d-lambda(-M-2L)^2/4, negative for large L, so that final positive-measure input genuinely excludes this residual family. This is an auxiliary continuum contact/subtraction example, not a proof of literal finite-lattice RP or a Wilson-Majorana counterexample.

## Scope

This closes the conditional analytic gap specific to twice-subtracted p² log^r p growth, including globally possible e3,e4 modes missed by a single quartic polynomial ansatz. The actual Wilson D06 long scalar angular problem remains open: (i) complete physical scalar transfer after contacts on an infinite-volume same hierarchy; (ii) actual axial and, critically, diagonal line positivity with the necessary measures; (iii) exterior physical momentum growth and continuum distribution represented by such a continuous C away from zero; (iv) zero-momentum distribution and full source hierarchy separately. The previous actual strict-subpole microscopic diagonal RP obstruction does not show the limiting conditions fail, but they cannot be assumed. No new actual far-shell a gain, no scientific milestone credit.
