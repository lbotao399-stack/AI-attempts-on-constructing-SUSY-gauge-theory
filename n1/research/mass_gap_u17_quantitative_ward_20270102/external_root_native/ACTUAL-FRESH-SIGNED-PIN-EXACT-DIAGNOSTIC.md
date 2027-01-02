# Exact physical signed Pin source and exhaustive arithmetic diagnostic

January 2, 2027. The old actualStationaryHPin definition is
unavailable in the reviewed tree and the actual band price
receivers correctly require its unitary-entry inequality.
This packet reconstructs the physical Clifford action on the
actual Paper gamma representation rather than postulating an
arbitrary spin transform.

At actual Paper.Step02 gamma matrices, the Euclidean Clifford
relations are exact. For each physical axis i let
U_i=Gamma gamma_i. This is unitary and conjugates gamma_i to
minus gamma_i while leaving all other gamma_j fixed. For
distinct axes i,j let U_ij=((1+i)/2) Gamma(gamma_i-gamma_j).
Its unitary norm follows because gamma_i-gamma_j has norm
sqrt(2) on every spin and |(1+i)/2|^2=1/2. Its conjugation
transposes gamma_i and gamma_j, fixing the other two.
The rational complex phase relative to the conventional
Gamma(gamma_i-gamma_j)/sqrt(2) cancels in spin conjugations.
Each single reflection anticommutes with Gamma; hence the
product gives the genuine physical orientation parity.

The literal sorting procedure successively left-multiplies
the current permutation by swap(current i,i) for i=0,1,2,3.
After each step that index is fixed, with previous indices
untouched by injectivity. The final permutation is identity.
Each swap is self inverse, so the inverse product implements
the original permutation. Multiply the corresponding four
spin swap factors in the original order and then the physical
axis sign factors. This realizes sign-before-permutation,
i.e. gamma_i -> eps_i gamma_(sigma i).

Paper.realForm commutes antiunitarily with every original
gamma and Gamma. Our axis flips commute exactly, while the
Gaussian-rational transpose normalization can contribute a
unit phase. Therefore the physical antiunitary structure is
preserved by the resulting spin conjugation. For a proper
channel chirality is unchanged; for an improper channel its
sign reverses, so the original signed full-band parity and
graph complement/adjoint convention have the correct
physical action. One must still bind the actual old signed
site pullback, seam, and graph H action to this convention
before it may replace the unavailable historical HPin.

Exact diagnostic (attached script) on all 24 permutations
and 16 sign tuples used Gaussian-rational arithmetic only:
384/384 unitary matrices; every Clifford generator conjugation;
chirality parity; antiunitary equality up to one of 1,-1,i,-i;
all spin entry squared norms <=1. The values are the literal
Paper.Step02 matrices and Paper.Symmetry realForm, not a
floating approximation or a fit. No native proof compile was
run. The associated Lean source proves the intended entry
bound through ordinary unitary-group membership once its
finite elementary proofs are actually replayed. It is a
fresh source candidate, not historical-byte equality.

For the fresh selected path compiler adopt this explicit
matrix only at the pre-fit physical source boundary. Any
other unitary spin lift with the same Clifford conjugations
differs by a scalar phase because the 4-dimensional complex
Euclidean Clifford representation is irreducible; phase
cancels in matched conjugations. However equality of the
original numbered path labels and their exact coefficients
still needs the actual signed path-map receipt, rather than
merely invoking representation uniqueness.
