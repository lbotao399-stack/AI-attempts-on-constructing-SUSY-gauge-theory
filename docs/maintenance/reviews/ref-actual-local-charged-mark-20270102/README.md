# Pointwise vanished physical charged local marked channels on the fixed smooth intake

This is a genuine normalized marked estimate (identically zero), but only
for charge-nonneutral separated words, single centered bilinears, or odd
exterior parity. It does not solve neutral even local sources, and does
not assert that every individual native CAR changed-mask channel is
charge homogeneous. Same new fixed c and same normalized physical history
as the smooth top/evolution packets; not another source fit.

## 1. Pointwise index and the actual local sigma transformation

The exact #1639 Paper.Step11 proof uses index_multiple to choose B0;
for each B>=B0 it gives epsilon>0 and the pointwise assertion J for
N=M*2*B: on raw configurations with EVERY fine face chord<=epsilon,
Regular(fermionLinks U) and latticeIndex cut (fermionLinks U)=4k.
In its target bilinear proof the raw weight nonzero implies this
hypothesis by Finset.prod_ne_zero_iff, the positive-plane cutoff,
plaquette_flip and size_inv. Our new fixed c support is below this
epsilon. We keep the actual period divisibility, not any arbitrary
N or an arbitrary repaired intermediate field.

Use literal Paper.Block.fiber at that field with its actual kernel;
for alpha=pi/2 the factor exp(i alpha index)=1. The exact
fiber_rotation and Paper.Invariance.site_quarter give, before gauge
integration,

    fiber(subst(diagonal quarter) A)=fiber(A),                 (1)

with quarter(p)=i^(chirality p), chirality p=+1 for upper two spin
indices and -1 otherwise. Thus any homogeneous A of integer charge
q not divisible by four has fiber(A)=0, including when its vacuum
fiber is zero. This is an undivided linear identity.

The literal Paper.Bilinear.fiber_bilinear already proves one common
nonzero Gaussian normalization kappa_N for every cut, field and
site. Consequently its bilinear_vanishes theorem gives

    B_U(latticeField(x,bilinear(u)))=0

on these fields, where B_U(F)=berezin(gaussian(C D) F). On zero-weight
fields the product is zero as well. Hence for every actual bounded
measurable scalar event/mark h(U), the physical lattice integral
of h(U) times that one centered bilinear is exactly zero. Since
Paper.step03 proves the original denominator nonzero, this is a
normalized exact zero, regardless of volume, rare threshold and
field rescaling. No absolute minor comparison or vacuum Pfaffian
division.

## 2. Ordered separated physical words

The same pointwise statement extends to a separated ordered list of
actual fields: the fermion lattice sites x_j must be pairwise
distinct. Let A_j(sigma) be
* plainBilinear(x,u), exactly Paper.Bilinear.plainBilinear, for a
  bilinear (its charge is +2 for u=true, -2 for false);
* sum_a fieldStrength U x rho sigma a * gluino(x,alpha,a) for a
  strength insertion, now interpreted as sigma, with charge
  chirality(x,alpha,a) determined by alpha (the gauge coefficient
  does not transform).
Keep the original order of all odd factors.

The literal shear of Paper.Bilinear sends sigma to xi+lambda,
and the doubled kernel becomes block diag(-C, C D). The xi
Gaussian is nondegenerate with normalized two-point function
C_{q p}; it is zero unless p and q have the same lattice site,
and all its higher moments are its signed Pfaffian pairings.
Integrate xi at fixed U. In the expanded ordered product
A_1(xi+lambda)...A_r(xi+lambda), all cross-site pairings vanish.
Within a strength factor no possible pair; within a plain
bilinear the exact local pair has scalar -6 by Paper.six.
Every surviving local xi contract removes two consecutive
letters of that bilinear factor and hence crosses preceding
uncontracted lambda letters with even sign. Repeated color
summation inside each factor stays in its original order.
Gaussian integration leaves

    fiber(A_1 ... A_r) = kappa_N B_U(F_1 ... F_r),              (2)

with precisely the original physical F_j=latticeField x_j U
(field j), including the -6 scalar once per bilinear and
the same nonzero orientation-fixed Gaussian normalization
as fiber_bilinear. Equivalently this is the same local
Wick rule used in author #3125 Cutoff.Separated (head
a28f627c485af51c3b42fdce1bd37ce26f5ed5a2), not a theorem that
arbitrary products of already Wick-averaged same-site fields
equal the Wick average of their product.

Each A_j is an eigenvector of the local quarter substitution,
and it is an algebra homomorphism. Thus the product has phase
i^Q, Q=sum of the above charges. For Q not divisible by 4,
(1),(2) imply B_U(F_1...F_r)=0 pointwise on nonzero physical
weight. Let h(U) be any bounded measurable scalar marker
(including a fixed actual rare read, cutoff/guard failure,
or any actual auxiliary tag/forest factor integrated against its
original normalized kernel). If h depends also on that kernel,
integrate it against the actual conditional probability given U;
assuming measurability and integrability, the same zero holds
for the resulting scalar h(U). It must not act on the fermion
letters or replace their source. Then

   expectation(beta,c,h(U) F_1...F_r) = 0.                     (3)

This holds for each separated tuple of finite smeared field
positions, with the actual normalization and actual renormalized
scalar/gauge factors (no bound needed for the magnitude of h
except well-defined integrability). A finite sum of such zero
terms is zero. Odd number of strength fields gives an even
simpler exact vanishing even at collisions: the total exterior
degree parity is odd and the Gaussian has even degree while
the top dimension 12N^4 is even.

## 3. Coincidences and changed mask scope

Actual same-site products can have cross-factor xi contractions.
These do NOT follow (2) by the separated proof. The inverse
Gaussian average of a raw product has additional contact terms,
whose charges can differ by two per same-chirality contracted
pair. The simple polynomial test in verify.py exhibits that
failure. The sharp charge-zero assertion for one physical
bilinear remains pointwise and exact; at general coincident
tuples retain the original contact terms and their own source,
not a fictitious charge rule for raw uncorrected products.

Similarly a selected native CAR channel may have different
grade from the full original physical word. Only an event
which is scalar multiplication of the complete actual physical
source, or a projected channel with an independently established
actual quarter eigenvalue and same law, is covered by (3).
No automatic vanishing of each channel of the changed-mask
decomposition; no use of Fig. (3) to drop neutral terms.
In particular two separated opposite-chirality bilinears,
two strength fields of opposite chirality, and four equal
chirality strength words can all be neutral mod4. Their
normalized rare estimate needs the actual local source
comparison; neither this packet nor the previous vacuum
Markov bound solves it.

Diagnostic verify.py uses exact finite Grassmann polynomial
expansions with site-block diagonal Gaussian contraction to
check the distinct-site multiplicative identity through
multiple bilinears and odd fields, and a coincident collision
counterexample. This is not a native strict compile.

## 5. Stronger exact integer-charge support, not merely mod-four

Paper.Block.fiber_rotation is stated for EVERY real alpha, not
only pi/2. The actual siteRotation is exp(i alpha onSpin gammaFive).
Paper.Invariance.five_diagonal proves the latter matrix is the
diagonal of integer chirality. Thus any of the same separated
products A above has substitution scalar exp(i alpha Q) for
every alpha, by diagonal matrix exponential and algebra
multiplicativity. On the literal physical nonzero support,
latticeIndex=nu=4k is real integer. The exact identity is

   (exp(i alpha Q)-exp(i alpha nu)) fiber(A)=0  for all alpha.

If Q!=nu choose alpha=pi/(Q-nu); the two exponential phases
differ by -1 and are both nonzero. Hence fiber(A)=0. By the
same undivided Gaussian averaging (2), the raw separated
physical source B_U(F_1...F_r) vanishes unless nu=Q.
For the empty word A=1 this says the physical vacuum vanishes
whenever nu!=0; no positivity or inverse is required for that
vanishing. Thus the actual probability in the separate vacuum
packet lives entirely on index zero. A charge-four separated
source is allowed only on index four, a sector with identically
zero vacuum density (and similarly for any nonzero multiple
of four). This is a support selection rule, not existence of
a nonzero source or existence of such sectors at every period.
It shows why a proof of normalized marked control cannot assume
pointwise absolute domination by the physical vacuum density
for all charged marks. Even neutral Q=0 leaves the true problem
of accidental index-zero zero modes and local inverse/minor
bounds. The argument does not assert the integer-charge property
for an unresolved coincident contact product or individually
nonhomogeneous native CAR components.

## 6. Exact target TimeOrdered excludes coincident tuples

This separated scope covers every nonzero summand of the actual
Paper.Target.latticeCorrelation for a TimeOrdered test function.
Indeed the sum is over x : Fin k -> Lattice N; if x i=x j with
i<j, then position a (x i)=position a (x j), in particular their
time coordinates agree. The argument tuple is then outside the
strictly time ordered set containing tsupport f, hence f=0.
No large period limit or positive separation bound is needed
for this elementary zero. Expand the original finite
renormalization sums using Z(l_j,m_j); even if Z mixes chiralities
within each permitted parity, each elementary word m_j has its
own Q and exact above support. Therefore for every actual
TimeOrdered test, on the same finite fitted physical law,
one may remove all terms with Q not divisible by four before
the physical integral (or retain Q=4k and restrict its numerator
to the exact index=Q). This is valid term-by-term with arbitrary
scalar rare/read events if integrable. It does not impose
chirality block-diagonality of the original Z or prove any
uniform physical estimate for the surviving terms.
