# Exact constant massIntegral orientation in the old linked source convention

The old pointwise raw source theorem is
ActualOrderedWordBinding.actual_raw_word: literal original-charge
Berezin coefficient = orientationSign N × fieldWord(linkedConfig ...).
This is an unnormalized identity; fieldWord and vacuum are the
actual finite ordered source coefficients, not defined as ratios.
orientationSign N is the sign of the relative Fintype.equivFin
permutation in ActualBerezinOrientation. To use the normalized
literal massIntegral receiver for the absolute weighted native
density, one more scalar equality is needed. It is not permissible
to replace orientationSign with massIntegral simply because both
cancel in normalized expectations.

For the physical even period N=More m*B, this equality is exact.
The literal charge C_t=+JΓ is the negative of the old charge C_o.
The full dimension is d=12 N^4 and d/2=6 N^4 is even, so replacing
C_o with -C_o leaves the constant top coefficient unchanged.
The previous matrix Gaussian source convention proof uses
iI with det(iI)=1 and gives the same result for F=1.

In the already-verified old ordered source, charge_equal
(ActualKernelReindex) identifies the literal old-charge matrix
on the actual shifted site order. NativePairIndex.pairNative_J
and native_pair_chir_diagonal express J and Γ in explicit
PairSlot order: J blocks [[0,1],[-1,0]] and Γ is the constant
chirality sign in each pair. Thus old C_o has one 2x2 block
[[0,w_a],[-w_a,0]] with w_a=localPairWeight at that pair.
The already-checked localPairWeight_prod is exactly -1 per site,
and chargePairPerm_even says that reordering the actual whole
12-slot local basis into these pair blocks has sign +1. There is
no site count or orientation ambiguity. The product over all
pairs is (-1)^(N^4)=+1 for even N. Reversing every block for the
literal charge multiplies this by (-1)^(6N^4)=+1.

An elementary proof of the normalized Pf coefficient for this
paired block matrix is exact in every finite size. In
FlatGaussianOrdered.orderedWord_sum at k=0, the only nonzero
permutations send each input consecutive pair to one complete
output pair. Such permutations are uniquely a permutation of
the p pairs and one of two flips in each pair, hence 2^p p!
terms. Pair permutations have sign +1 (two slots per block),
and a flipped pair has both one sign reversal in the permutation
and one in the antisymmetric block entry. Every summand is
therefore the same product of all w_a. The explicit prefactor
1/(2^p p!) cancels the count. This also proves the empty p=0 case.
In particular the old flat constant-charge ordered coefficient
is exactly 1. Equivalently, the Grassmann gaussian factors into
a product of (1+w_a θ_a0 θ_a1), whose top coefficient is the
same product; the paired blocks commute and square to zero.

By ActualOrderedWordBinding.ordered_word_all_degrees at k=0
with the literal constant-charge matrix, and
ActualBerezinOrientation.berezin_orientation, it follows that
the literal fixed Paper.massIntegral N equals
orientationSign N at the actual even N, not just that both
are nonzero. Thus the old pointwise raw identity divided by this
same massIntegral is exactly the literal normalized coefficient,
with no additional sign. This proof relies only on the constant
charge matrix, the finite ordering, and even period; it does
not assume invertibility of the physical massless overlap.

This is a source-level derivation awaiting the finite block
permutation count or equivalent Grassmann product formalization
on the actual old Flat source. The present literal normalized
receiver is deliberately phrased with massIntegral, and this
extra equality is not silently treated as a compiled theorem.
If the objective is only normalized expectation equality, the
common orientationSign cancels directly via the existing
ActualLinkedIntegral.literal_raw_normalized; absolute weighted
identity additionally needs the exact scalar proved here.

Independent exact replay: verify_mass_orientation.py passed 91,430
signed Pf summands, including full permutations for up to four pairs,
all matched 2^p p! permutations for up to six pairs with varying
signed weights, and the actual 12-component spin/color local order.
The local pair order is [0,3,1,4,2,5,6,9,7,10,8,11], even; old
block weights are [-1,-1,-1,+1,+1,+1], literal reversal also
has product -1. Every tested even period gives +1 total.

A source candidate MatchedPfCount is staged separately against
Paper.Pfaffian, with exact equivalence between matched permutations
and a pair permutation times a function to Bool, including the
unnormalized 2^p p! factor. This proof is not yet native-compiled;
the replay above is only a finite independent verification.
