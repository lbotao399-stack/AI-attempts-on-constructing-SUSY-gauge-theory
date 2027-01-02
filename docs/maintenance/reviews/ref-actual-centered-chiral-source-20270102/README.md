# Exact chirality-preserving physical marked transport through the literal centered block

Continuation of the actual centered GW offspring/source packet
bfa7b5da08423300224ad114b8edeb2e88e19ac8. This resolves the
chirality-odd part of its local reconstruction into an *exact
local signed contact*, yielding a chiral low map and a high Wick
kernel with NO same-chirality contraction. The proof works directly
at all ranks, including the actual index-nonzero sectors, and never
divides by the physical massless Pfaffian. Still one fixed-field
Gaussian block with the literal Paper.Step06 map; not the later
gauge-integrated native stationary flow.

## 1. Chirality-odd reconstruction is an exact coarse contact direction

Use the prior notation D, B, P=B*B, A=D+P, G=A^-1,
L=G B*, H=B G B*, E=I-H and actual normalized GW coarse kernel
D_c=2E. Fine and coarse grading are Gamma_f,Gamma_c; B
intertwines them and their respective C and realForm. All
original GW identities hold for D and D_c even at zero modes;
A is strictly accretive. Let

   Z=(G+G*)/2, Y=(G-G*)/2,
   L_e=(L+Gamma_f L Gamma_c)/2=Z B*,
   L_o=(L-Gamma_f L Gamma_c)/2=Y B*.

Here Z is grading-even, Y grading-odd because
G*=Gamma_f G Gamma_f. Use the original fine GW relation,

   Gamma_f A+A Gamma_f=2D Gamma_f D+2P Gamma_f.

Multiplying by G on both sides and by B* on the right gives

   Gamma_f L+L Gamma_c
      =2 G D Gamma_f D L+2 G P Gamma_f L.

Exactly D L=B* E, G D=I-G P, and G P B*=L.
Therefore the first term on the right equals
2(B*-L) Gamma_c E and the second equals 2L Gamma_c H.
Since H=I-E, the exact algebra gives

   Gamma_f L-L Gamma_c=(B*-2L) Gamma_c D_c,
   Gamma_f L Gamma_c-L=(B*-2L) D_c*,

where the second uses the exact coarse gammaFive hermiticity.
Hence

       L_o = (L-B*/2) D_c* =: N D_c*.                       (1)

No small coefficient on L_o is needed, and no inverse of
the coarse physical kernel is involved. All operators here
have the actual previously established local decay.

## 2. Exact coarse physical sigma contact identity at every rank

Let the actual coarse sigma=lambda+xi with normalized
independent negative-noise Gaussian xi of covariance -C_c,
the original Paper.Bilinear convention. Let B_c be the
coarse undivided raw top integration with normalized xi
average; never divide by its vacuum. For an arbitrary
ordered exterior polynomial F(sigma), differentiation in
a sigma component is the usual LEFT graded derivation:
on sigma_(i1)...sigma_(id), deletion of slot j has sign
(-1)^(j-1), and summing all such occurrences is necessary.
The identity holds also if some labels repeat (the exterior
polynomial may already be zero), and then derivative and
pairing signs cancel as required.

The raw Gaussian action is quadratic with skew matrix C_c D_c.
Berezin integration of a total left derivative is zero, and
the derivative of its Gaussian is (C_c D_c lambda)_q times
the Gaussian (even). Therefore, with the inserted letter FIRST,

   B_c((D_c lambda)_p F)
        =sum_q (C_c)_(p,q) B_c(deriv_q F).

Here C_c^-1=-C_c; the determinant vacuum need not be nonzero.
The same integration by parts over the actual negative xi
Gaussian, or its finite signed Wick expansion, gives

   B_c(xi_p F)=-sum_q (C_c)_(p,q) B_c(deriv_q F).

These identities are polynomial in the actual coarse kernel
and fields, not inverse covariance formulas. Since the
original GW real relation gives
D_c*=(2D_c*-I)D_c, their linear combination is exactly

   B_c((D_c* sigma)_p F)
      =sum_q W_(p,q) B_c(deriv_q F),
      W=(D_c*-I) C_c.                                      (2)

In particular every letter in L_o sigma=N D_c* sigma can be
contracted against any other original coarse letter in its
proper graded order, with coefficient N W. The same formula
applies against another L_o or an L_e letter by linearity of
the derivative and their actual coefficients. For a letter
not first, move it to the front with precisely its exterior
sign; after deletion preserve the remaining order. Choose
the earliest remaining o-labelled letter for this recursion,
and sum over all other possible partners. This enumerates
each partial pairing containing every o-letter exactly once:
the earliest o fixes its unique partner in any pairing.
No independent sign, extra factorial or pointwise vacuum
inverse. Uncontracted low letters are all L_e.

Combining with the exact high-coarse contact map of the
preceding packet, the corrected high covariance is

   K_new=K_high+2(Q1-Q1^T+Q2),
   K_high=G C_f-C_f+2 L C_c L^T,
   Q1=N W L_e^T,     Q2=N W L_o^T.                         (3)

Here Q1 lists o-left/e-right contractions, -Q1^T the
e-left/o-right ordered contractions, and Q2 the o/o
contractions. Factor two is precisely from the two low
letters sqrt(2)L of the prior source identity. The
following direct algebra proves Q2 is skew even at singular
fields. This makes these covariance entries a valid finite
Wick kernel (no positivity or invertibility assumption).

## 3. Exact all-rank antichiral high covariance

The crucial fact is that K_new, not merely its inverse
representation at nonzero Pfaffian, is strictly antichiral.
All following equations use the actual normalized GW
relations and G only. Work with matrix K C_f^-1, since
C_f commutes with Gamma_f. The C-transpose symmetry of G
and G*, and the spin-intertwining real B, hold from the
previous Schur packet. Set M=G-I/2 and N0=I/2-Z.
Since D_c*=2(I-B G* B*),

   R:=B*(D_c*-I)B = P-2P G* P.

Equation (1) says Y P=M B* D_c* B=M(P+R).
Consequently M R=(Y-M)P=N0 P. Using C-transpose and
the actual transposes of B,L_e,L_o then gives

   Q1 C_f^-1 = N0 P Z,
   (-Q1^T) C_f^-1 = Z P N0,
   Q2 C_f^-1 = N0 P Y.                                     (4)

For the last matrix to define a skew covariance, note
the exact G+G* identity before any coarse inverse:

  G+G*=2 G* D*D G+2 G*P G
      =2 I-2(G*P+P G)+4 G*P G.

Taking grading-even and grading-odd parts of this equality
with G=Z+Y gives respectively

   Z = I-ZP-PZ+2ZPZ-2YPY,                                  (5)
   0 = YP-PY+2ZPY-2YPZ.                                    (6)

Equation (6) is exactly N0 P Y=Y P N0; using the
C-transpose of each factor proves Q2^T=-Q2 globally.
Moreover K_high C_f^-1=G-I+2G P G because
L C_c L^T=G P G C_f.
Inserting (4) into (3), its grading-even part is

    Z-I-2ZPZ+2YPY+PZ+ZP,

which is zero by (5). Since C_f commutes with Gamma_f,
this proves the actual high kernel identity

    Gamma_f K_new + K_new Gamma_f^T = 0.                    (7)

This is a finite algebraic identity on every admitted raw
field, including topological zeros and accidental index-zero
zeros. It is NOT an extension by density of invertible
fields (which would fail on nonzero-index sectors).
No D^-1 or D_c^-1 was used in (1)--(7).

All matrices in (3) are the local G, finite centered B,
local coarse D_c and their products. The same weighted
Schur convolution argument gives uniform exponential
locality of K_new, N and L_e in the actual physical
fine/coarse centered distance; a sum over coarse centers
retains a positive rate via the distance triangle
inequality and the uniform four-dimensional shell count.

## 4. The resulting actual all-word source identity

With p_step=Pf(C_f A)/Pf(C_f) * 2^(-d_c/2) precisely as
in the previous Schur packet, combine the original signed
high Wick identity with the elimination (2),(3).
For every ordered polynomial F of the original physical
fine sigma, at fixed actual gauge field,

  B_D^sigma(F(sigma_f))/Pf(C_f)
     = p_step *
       B_Dc^sigma(W_K_new F(eta+sqrt(2) L_e sigma_c))
                                                  /Pf(C_c). (8)

The Wick operation averages only the formal high letters
eta and keeps all original ordered low factors. The
factor p_step is the same actual unmarked positive
determinant before gauge integration. Equation (8) is an
undivided identity, equivalent to the original raw
latticeField dictionary for separated physical tuples.
All finite local coincident contacts can be carried by
that dictionary; they are not silently redefined.
At the microscopic single chiral bilinear, the physical
field with its original -6 contact is precisely the
plain same-chirality sigma bilinear. The high self
contraction between its two letters is exactly ZERO by
(7). The surviving term is the same-chirality low
bilinear with two chirality-preserving sqrt(2)L_e
coefficients and their actual open positions/color.
No generated scalar or mixed chirality from that
single marked bilinear at this fixed Gaussian step.
For a strength mark, its single sigma letter also has
no possible high self contraction. Products of marked
fields only have high cross-contractions between opposite
chirality, with the exact original separation and signs.
At distinct microscopically distant insertions these
specific cross-contraction coefficients decay exponentially
in their physical fine-lattice distance before gauge
integration.

## 5. Concrete reduction of the remaining normalized one-step source bound

For a fixed ordered field product on the literal centered
block, the coefficient sum of sqrt(2)L_e for one fine slot
is bounded by a constant independent of the fine volume,
by its rooted spatial Schur bound; its restriction to
distance>R has weighted tail <=C exp(-a R) for some
a>0. A fixed degree d product thus gives a weighted
absolute sum bounded by a constant depending on d and
its original physical/gauge coefficients, not the fine
volume. The high Wick pair coefficients between separated
targets are similarly exponentially small. Track every
actual raw origin/partner, not just combined coefficient.
A term which has a high cross-contraction or a long low
path has an exponentially small coefficient in the
actual original separation or chosen tail radius, with
the usual fixed-degree pairing count.

To convert that to a normalized bound on the SAME
physical integrated law, the remaining *coarse* raw
ordered word uses at most d sites for each tuple, and the
positive local auxiliary mass majorant packet applies
to the actual GW D_c (accretive, C/realForm and skew).
The actual nonnegative gauge scalar is w_rel p_step,
not an independent observed vacuum or a fresh fitted
mass, and its unit partition is exactly Z_rel by (8)
at F=1. Therefore the remaining ingredient is a
uniform integrated local coarse mass-response ratio
for this SAME pushed state, or a stronger rooted
marked receiver. A pointwise deterministic replacement
by the vacuum is forbidden (the flat-toron obstruction).
When such a ratio is supplied, one-step high and
long-tail marked errors gain their true exponential
local coefficient uniformly in volume from this
formula. This is a concrete reduction, NOT the claimed
uniform ratio or a full continuum source bound.
In particular the physical renormalization factors
and gauge strength coefficients still must be
incorporated. Subsequent integration over fine gauge
variables makes the retained law non-Gaussian; neither
(1) nor (8) can be iterated on that state by treating
it as a single new overlap matrix. The original native
stationary/all-role source transfer remains a distinct
binding. No T05/T13 grade or native strict replay.

verify.py checks the exact chirality-odd map, polynomial
covariance algebra, skewness and antichirality on 11 exact
rational GW models, including singular index-zero,
index±2 toy and index4 toy. The invertible cases
additionally verify the actual corrected full sigma
covariance equality. The mathematical all-rank proof
does not require invertible approximation.
