# Exact all-orders two-transverse-tag cofactor on the original B08 native subnetwork
Pin the actual nonzero magnetic source at t0,t11 and two adjacent spatial lines of 2xMCJf; use exactly their two original endpoint transverse tags z0,z11, all interior temporal hops and original onsite a=4+m. No new edges or gauge marginals; tags count only original Berezin incidence. Set p=z0 z11, x=a^-1, y=a^-12, t=py²/4. All sums are divided by the SAME fixed open vacuum Pf before transverse incidence. This is an open coefficient of the original exterior tensor, not the model with other incidences discarded as a claimed physical measure.

Let G and A=G V0, B=G VL be the literal endpoint inverse/hop blocks. A²=B²=0, T=AB+BA, so K=z0A+z11B has K²=pT. Same-line marked entries come from (I-pT)^-1 G, since K changes spatial line. For one analytic color eigenvalue r of the real SO3 even product R, check exact 16×16 relations:
 T (T+y²r I/4)(T+y²r^-1 I/4) = 0;
 det(I-pT)=(1+t r)^4(1+t/r)^4.
The two source traces E_j(T^n G) at n=0,1,2 and this exact matrix identity give, to ALL orders by recurrence or rational continuation, 2y/(r+t) and 2y/(r+t)+p x² y/(1+t r). The Taylor germ at p=0 is enough and denominators do not vanish on 0<=p<=1. No use of approximate inverse or truncated series for the answer.

The literal signed open Pf ratio is D(t)^2 with D=det(I+tR). Indeed line parity gives det(I+K)=det(I-K), so det(I+K)^2=det(I-pT). Across all three color eigenvalues, det(I-pT)=D^8, since real SO3 has reciprocal spectrum; quarter root with the actual p=0 orientation yields D². Thus the two oriented cofactor matrices after multiplying the Pf are 2y D adj(R+tI), and that plus p x² y D adj(I+tR). All factors are inside the same integration. This exact polynomial, not separately normalized inverse average, also shows finite degree before gauge integration.

The active even product R is actual SO3 Haar. Put W=Tr R. Then D=1+Wt+Wt²+t³, Tr adj(R+tI)=W(1+2t)+3t², and Tr adj(I+tR)=3+W(2t+t²). Conjugation makes the average color matrices scalar; E W=0, E W²=1 give 1/3 the expected trace on physical color3. The actual nonzero source F at both endpoints and full Clifford contractions supply F². Exact coefficients:
 C1=F² (2y/3) (t+6t²+2t³+3t⁵),
 C2=C1+F² p x²y(1+2t²/3+2t³+t⁴/3).
Haar kills the possible top degree p6; both are degree five with positive leading coefficient. At p=1 (both selected original link incidences on), and throughout the actual bare cap, both are strictly positive. The centered lower-lag-only original source contribution is exactly d_j=−C_j/2, with the actual upper lag source zero for this incidence. The degree2 and degree4 coefficients agree with the independent previous computations. This is not a bound on the result after contracting other external tensors.

For 0<p<=1, t<2^-49 throughout the original cap. The residual *after the order-four term* has only degree p>=3. The first formula's omitted part relative its order-two is 2t²+3t⁴<3t². The second additive polynomial's omitted part is (2/3)t²+2t³+t⁴/3<3t² times its degree-two part. Hence for either projected scalar, the entire selected-channel all-orders residual beyond degree four is <2^-96 times its degree-two contribution. This bound does NOT sum patterns using other real links, exterior tensors, arbitrary staples, full Ward indices, or assign any A credit; no Git.

Cold replay with SymPy: python -I -B -W error check.py | cmp - check.out.
