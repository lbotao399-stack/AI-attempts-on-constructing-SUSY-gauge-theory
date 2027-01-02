# Actual arbitrary-residue ideal local charged residual: same polynomial norm L^-5

This is a deterministic local-rooted ideal two-arm estimate from the original native Fir/Rush difference-arm suppliers. It distinguishes a **full matrix zero-jet** residual from an input whose measured projected finite mass happens to vanish. The latter alone is not sufficient. It is not the stochastic selected all-depth bound or the complete physical support-indexed tariff.

## 1. Uniform actual difference rows including residue crossing

Use fixed j≥4 and odd L,M. The literal Rush/Livery.pricelet with D of length 0,1,2 supplies Width sigma C lace(|D|,L) for the actual coefficient of coverlet at any input residue r, output residue zero, all spin entries. Choose one common sigma>0 and C for the finite set of these D (and actual two type/conjugate conventions), using the original uniform families. Here lace(k,L)=L^(-3/2-k). Laurent.Width is the absolute sum with factor exp(sigma*size z); in particular every fixed polynomial moment is paid by that same exponential margin via sup_{s≥0}(1+s)^p exp(-sigma s)<∞. No volume count, no unproved derivative of an approximate continuum arm.

For an input fermion site on the lifted block decomposition x=L k+mid(L)+r, form the actual cover row A(x,y) for coarse sites y by coefficients of paint(r,[],p), indexed by z=y-k. Rewrite its Fourier row as exp(i p·k) paint(r,[],p). If x advances one positive fine coordinate, either residue r advances without changing k, or r' = r+e_a−Le_a and k'=k+e_a on the crossing coordinate. In both cases each alias factor in the new row equals old factor times exp(i aliasAt(p,l)_a): crossing contributes exp(i p_a) exp(-i L aliasAt(p,l)_a)=1, since L aliasAt=p+2πl (integer reciprocal). All other terms of the alias arm independent of r and k. Therefore the exact fine forward difference of this **whole translated cover row**, Δ_a A(x), is the literal row exp(i p·k) paint(r,[a],p), not a generic smooth interpolation. Repeating gives Δ_bΔ_a A(x)=the actual paint(r,[a,b],p) row, with all native first/second difference signs and alias carries unchanged. This also follows from original Rush/Livery.rideD using sentry. Conjugated reader uses conjugate coefficients and same difference bounds; no extra AP phase. Negative increments are backwards telescopes of these same forward differences.

Denote the ordinary row coefficient l1 norm with a fixed polynomial moment around k by ||·||_{p,k}. Thus all three actual difference tariffs are bounded by C_p L^-3/2, C_p L^-5/2, C_p L^-7/2, respectively. Constants depend on fixed native j,p and common actual arm strip but not L,M,input residue. At any point within distance ≤C L of a chosen fine anchor a and its containing fermion block b, the block k stays within a fixed number of coarse steps of b; hence the same estimates hold in norm about b, with enlarged fixed constant. These assertions concern analytic covering coefficients; finite AP wrap is discussed below.

## 2. Local source and exact zero assumptions

Let K(x,y) be the actual ordered skew degree2 charged source matrix on a complete signed lifted input roster relative to an actual fine fermion anchor a. It can be arbitrary in its full same-side slot spin/color matrix, not only its invariant mass component. Assume FULL matrix moment equalities
   sum_xy K(x,y)=0,
   sum_xy (x_mu-a_mu)K(x,y)=0,
   sum_xy (y_mu-a_mu)K(x,y)=0
for every axis, with original signs and all source labels included. The third follows from the second and skew symmetry but is retained. In contrast, zero projected scalar mass or zero finite-q read does NOT imply these identities. A physical canonical projection would need the full coefficient moment lift (or an additional proof of actual projection control); do not infer them from the old mixed-only jet basis or audit's global measured mass-zero condition.

Let p≥2 and d=max(|x-a|_infty,|y-a|_infty). Use actual input polynomial coefficient budget
   N_p = sum_xy (1+d)^p ||K(x,y)||_entry1 ,
where entry1 is sum of abs internal matrix entries. Complete original support labels are summed before claiming exact zero moments; for an absolute rooted estimate sum their tariffs without deleting provenance. The output is literal two-arm ideal coefficient
   K'(z,w)=sum_xy A(x,z)^T K(x,y) A(y,w)
with corresponding conjugated same-type arm if required. Preserve the actual original exterior ordering; transposition does not affect the absolute coefficient bound. No extra factor from translation averaging. Output norm is sum_(z,w) (1+max(|z-b|,|w-b|))^p ||K'(z,w)||_entry1.

## 3. Exact discrete Taylor subtraction in the same norm

For a fixed internal matrix S write B(x,y;S)=A(x)^T S A(y), a pair-output coefficient array. It is linear in S. Subtract its affine Taylor polynomial at (a,a) using actual positive forward differences:
 B0=B(a,a;S),
 linear part sum_mu (x_mu-a_mu) Δ_xmu B(a,a;S)+sum_mu(y_mu-a_mu)Δ_ymu B(a,a;S).
When summed with S=K(x,y), each subtracted term is exactly zero by the full matrix equalities, not by an approximate ideal cancellation. It is legitimate to subtract across all local source contributions at their common anchored ideal coefficient sum, not to infer zero on an arbitrary preselected physical owner component.

If d≤L, use monotone integer path in the eight coordinates from (a,a) to (x,y), all intermediate points within d of the anchor. For any unit positive or negative step the change in its forward first-difference from the anchored forward difference is a sum of absolute at most O(d+1) second forward differences (a negative move uses the forward difference evaluated one lattice step earlier and its negative sign). Summing O(d) steps gives the exact affine remainder bound by C(d+d²) times the maximal second-difference norm on the enlarged local path, zero for d=0. Two differences on the same endpoint have product row cost L^-7/2 times L^-3/2=L^-5; one on each cost L^-5/2 squared=L^-5. All rows in this regime are within bounded coarse displacement of b, so their polynomial pair norm about b is controlled. Thus
   ||B-affine||_{p,b} ≤ C L^-5 (1+d)^2 ||S||_entry1
                    ≤ C L^-5 (1+d)^p ||S||_entry1.

If d>L, no long Taylor path estimate is needed. The endpoint block centers are within C(1+d/L) of b, so the true maximum output pair weight is bounded by C (1+d/L)^p times the product of local polynomial weights about each actual center. This uses ONLY one factor of (1+d/L)^p for the maximum, not two. Hence
   ||B||_{p,b} ≤ C L^-3 (1+d/L)^p ||S||_entry1
              ≤ C L^-5 (1+d)^p ||S||_entry1
because d>L and p≥2. The constant subtraction costs C L^-3 and the linear subtraction C d L^-4, both similarly bounded by C L^-5 (1+d)^p on d>L. All bounds include fixed internal sums, with no new lattice dimension factor.

Thus for the full lifted local ideal charged residual
  ||K'||_{p,b} ≤ C_p L^-5 N_p.
Absolute summability permits summing the affine cancellation, since p≥2 controls the needed first moment. There is no global L^4 factor: this is a localized marker. Relative to the ideal localized engineering factor L^-3, the residual coefficient norm contracts with extra L^-2. With only constant matrix zero the same first-difference argument gives a weaker L^-4 bound for p≥1. If the nonzero relevant K0,M are separated by a true full-moment lift, they must still be transported by their own exact local multipliers and affine residue shift, not treated as residual.

## 4. Relation to physical source

This is for the actual deterministic covering rows, not a fake continuum window. On a finite AP lattice Rush.Cart.wagon preserves exact real wind signs and sums lifted coefficients. For a finite norm with minimal lifted distances the absolute periodization cannot increase the corresponding centered polynomial norm, because minimal distance ≤ any lifted distance and signs have modulus one; keep the true original input lift/sign so its full zero moments apply to the chosen pulled-back source. Comparison of finite moment extraction to these zero moments still requires original finite-q/winding-tail receipt. In particular a source defined only on finite sites cannot be declared to have zero covering moments without a specified lift and all required correction terms.

The fuller native PressB/Dark/Banker support charge is not merely N_p: projected paths/read owners, failed masks, H.den measured seats, phase/compensation and gauge derivatives all remain. This bound neither proves their support-indexed transfer nor applies automatically to the zero-*projected*-mass residual of an actual interacting source. It supplies the deterministic local degree2 building block for a genuine full zero-jet canonical source, pending actual measured closure, covariance/charge admission and engineering scaling on the same physical fitted history. No physical mass gap or T/score claim.
