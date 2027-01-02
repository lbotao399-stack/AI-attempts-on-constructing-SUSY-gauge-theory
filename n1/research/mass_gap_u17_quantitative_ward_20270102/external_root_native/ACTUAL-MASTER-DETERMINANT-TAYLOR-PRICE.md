# Explicit per-ticket local determinant Taylor price from actual selected row derivatives

This is a numerical supplier formula for the actual master short local determinant, complementary to ACTUAL-MASTER-DETERMINANT-RADIAL-COLOR-TRACE.md. It is not a bound on the signed long determinant paths.

Take the actual e window shared by its three physical colors in the master `actualExplicitMasterDetClassGradedMayerJan02`. Let B(s) be the restriction of `actualCorrectedDetRadialRowsJan02` to the exact physical column window and all touching selected input rows. Inactive identity completion is fixed, so the true restricted Gram is
A(s)=B(s)^*B(s)+I_inactive.
Use the original selected Gram lower bound mu>0 along this protected radial segment. All operations are finite, including the true complete touching roster, and the same selected mask is held fixed.

If b_j bounds the operator norm of B^(j)(s), j=0,1,2,3, then exactly by Leibniz and submultiplicativity the actual Gram derivative bounds are
M1=2 b0 b1,
M2=2 b0 b2+2 b1^2,
M3=2 b0 b3+6 b1 b2.
An actual signed weighted row/column norm for B^(j) may furnish b_j by Schur: b_j <= sqrt(r_j c_j), with r_j/c_j the actual maximum absolute row/column sums after the fixed selected mask and actual local column restriction. No count of the ambient lattice is inserted.

For R(s,u)=(A(s)+u I)^-1 and q=mu+u, the exact first derivative is -R A' R, and the next two derivatives satisfy
||R''|| <= M2 q^-2 +2 M1^2 q^-3,
||R'''|| <= M3 q^-2 +6 M1 M2 q^-3 +6 M1^3 q^-4.
These follow by differentiating the inverse identity and retaining every mixed ordering; no commutation of A' and A'' is used.

The actual localPair F(s) is half the integrated three-color diagonal block trace of AF inverse minus R. For all such s the integrable majorants give
|F''(s)| <= (3/2)(M2/mu + M1^2/mu^2),
|F'''(s)| <= (3/2)(M3/mu +3 M1 M2/mu^2 +2 M1^3/mu^3).
The factor 3 is only the actual local color trace, not the number of sites or signed channels. The literal original h0=h1=0 from the adjacent color trace source then gives
|Taylor2(F)| <= (3/4)(M2/mu +M1^2/mu^2),
|Remainder2(F)| <= (1/4)(M3/mu +3 M1 M2/mu^2 +2 M1^3/mu^3).
The original short current exponent grade1=0, grade2=-outer Taylor2 and grade3=-outer Remainder2 are bounded by these numbers with the single same outer (0<=outer<=1). If actual b_j<=K_j h^j, h=C_L poly(b)t on the nonzero protected short profile, the formulas give grade2 order h² and grade3 order h³, with explicit constants from K0,K1,K2,K3 and mu. This is a genuine per-ticket current price formula using exactly the master selected L source. It does not require a fitted difference of heat kernels or a new measure.

To discharge the actual uniform current receipt, bind r_j,c_j to the already counted true signed-path derivative source for the local touching rows along the same protected Vr and Tr, at strong rate then drop the rate. In particular b1,b2,b3 must be derivatives of the literal varying copied field L, not raw U or a different flat interpolation. The above does not prove those actual row derivatives, nor the separate long determinant path envelope. The positivity mu is a local selected Gram margin; no physical mass-gap premise is introduced.
