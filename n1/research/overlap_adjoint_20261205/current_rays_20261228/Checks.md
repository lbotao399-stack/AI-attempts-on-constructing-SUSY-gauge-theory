# Independent replication of the current comparisons

This layer is finite algebra. The definitions and proofs require no physical Ward theorem or input from a selected state. Their read order and strongest results are as follows.

1. [Rays](RAYS.md) §§1–2 establishes the all-order derivative minimum $j\ge c(r)$ before taking color invariants.
2. [Neighbors](NEIGHBORS.md) §§1–2 gives a necessary adjacent color condition for any ray spin. Section 3 eliminates the derivative scalar at $(r,h,j)=(10,2,24)$.
3. [Ten plus one](TEN-ONE.md) eliminates the full color-invariant space in cohomology at $(10,1,26)$, allowing all locations of the even derivatives.
4. [Ten ordinary currents](TEN-ZERO.md) proves five-factor generation at $(10,0,28)$, central dimension 218, and vanishing at $(11,0,28)$. For this part alone, only the one-ray lemma, finite transfer identity and invariant basis from the preceding papers are needed. Its proof uses neither of their finite exclusions.

## Standalone commands

Each calculation is a single file with no project imports. Use Python 3.10 or later, assertions enabled and NumPy. The recorded runs used Python 3.10.12. From this directory on the chosen compute host execute

    python3 -I -B -W error ray_count.py
    python3 -I -B -W error ray_colors.py
    python3 -I -B -W error ray_ten_one.py
    python3 -I -B -W error ray_local_packed.py
    python3 -I -B -W error ray_certificate.py 1009
    python3 -I -B -W error ray_certificate.py 1013
    python3 -I -B -W error ray_axis_cert.py 1009
    python3 -I -B -W error ray_axis_cert.py 1013

The compact transfer calculation uses exact integer operations, ordered harmonic projections and a partial matrix whose unknown initial entries are accounted for by the row order. The two runs use the same algorithm. They each give ranks at least 58 and 1971, hence the cohomology upper bound 218. See [1009](ray_certificate-1009.txt) and [1013](ray_certificate-1013.txt). The checksums on the entries refer to the exact blocks read in increasing cutoff and output order. The checksum includes the cutoff and the two block indices as decimal integers followed by the little-endian signed 64-bit coefficient array.

The determinant calculations supply independent lower bounds on cohomology. See [1009](ray_axis_cert-1009.txt) and [1013](ray_axis_cert-1013.txt). Here the same algorithm at each prime stops on reaching rank 218. With either set of evaluation points a nonzero modular minor certifies independence over the rationals. No probability estimate is used. Equality of the two cohomology bounds is a characteristic-zero argument. No dimension statement follows from agreement of primes alone.

Two additional implementations check subcalculations. Neither is needed for the dimension comparison once the displayed runs and their proofs have been verified.

    python3 -I -B -W error ray_local_spin.py
    python3 -I -B -W error ray_local_spin.py 8,4,6,5 8,4,6,3 8,4,6,1
    python3 -I -B -W error ray_local_spin.py 7,5,6,5 7,5,6,3 7,5,6,1
    python3 -I -B -W error ray_axis.py

The first three runs check all eight local cone ranks at the prime 1000003 with ordinary sparse arithmetic, see [first](ray_local_spin.txt), [second](ray_local_spin-8_4_6_5-8_4_6_3-8_4_6_1.txt), [third](ray_local_spin-7_5_6_5-7_5_6_3-7_5_6_1.txt). The [last run](ray_axis.txt) evaluates individual determinants at prime 1000003 and also finds 218 independent columns centrally. Its other derivative pairs are unused.

## Independent programs

The following three runs use the Python standard library alone.

    python3 -I -B -W error wedge.py
    python3 -I -B -W error spin.py
    python3 -I -B -W error minimum.py

[Exterior](Exterior.md) explains the different joint homotopy on sorted exterior words. Its [output](wedge.txt) agrees on both rank bounds. [Character](Character.md) proves the integer extraction of multiplicities in [spin.txt](spin.txt) and the final projection and test product in [minimum.txt](minimum.txt).

## First possible order at all lengths

The proof in [Minimum](Minimum.md) uses the one-ray result and the general local tests in the first two sections of Neighbors and the first section of Ten plus one. It does not use their ten-current counts. [Pencil](Pencil.md) gives two ways of constructing the products in every degree. The following independent checks require only the Python standard library.

    python3 -I -B -W error rows.py
    python3 -I -B -W error harmonics.py
    python3 -I -B -W error pencil.py

[Rows](rows.txt) tests the order on configurations against all competitors at a fixed derivative pair through degree ten. [Harmonics](harmonics.txt) tests the Cartesian relation matrices and the three-factor exchange through spin eight. [Pencil](pencil.txt) checks the sample ranks by integer elimination and the ordered leading terms by full expansion in the two middle layers. It also tests the loss of rank after removal of an endpoint. The bounds for every length use the proofs, independently of these finite ranges.

## Hamiltonian images

[Hamiltonian](Hamiltonian.md) proves a triangular vanishing theorem and determines the minimum scalar quotient by evaluated variations. Two independent programs use only the standard library.

    python3 -I -B -W error minimum_check.py
    python3 -I -B -W error top.py

[Small ranks](minimum_check.txt) uses exact fractions. [Top elimination](top.txt) uses signed bit sets, including a test at the first excluded cost. The two pairs of primitives at lengths seven and nine differ, so their integer coefficients differ.

## Cartan identity and two cubic shears

[Shears](Shears.md) uses a contraction on the actual color complex and a compatible contraction on the free lists. The independent [signed calculation](shears.txt) includes negative controls for both operators and the one-form action.

    python3 -I -B -W error shears.py
    python3 -I -B -W error ratios.py

## Lifting above the minimum

[Excess](Excess.md) gives explicit lifts using contractions and the even series. The [standalone test](excess.py) checks the triangular lift at the even count of (X1) with equality for each odd count through fourteen and excess through three. The initial minimum wedges are inputs to this check. The [output](excess.txt) gives the pivot counts by excess, the number of lower entries and the number of sign errors found in the control.

    python3 -I -B -W error excess.py

## Equality in the cubic bound

[The equality proof](Cubic.md) uses complementary minors and ordered vacancy assignments. The [control](cubic.py) expands the first-order terms of the signed minors independently, checks the exceptional row and tests the final rearrangement. See [the integer output](cubic.txt).

    python3 -I -B -W error cubic.py

## Integrity and replay

[The run list](runs.tsv) records the scripts, arguments and raw standard outputs of twenty-four successful single-CPU runs using Python 3.10.12. The dash in the argument field means an empty list. The files are identical to the respective executed source and output bytes. [The manifest](FILES.sha256) contains the SHA-256 digest of every other file in this directory. The local checks test both source pins, manifest, arithmetic summaries and agreement of independent outputs.

    python3 -I -B -W error check.py

To reproduce all runs on a compute host with NumPy installed, use the following command. This compares the entire standard output of each run with the corresponding saved file.

    python3 -I -B -W error check.py --replay

The invariant rank bounds need no assumption on the prime distribution. The particular integer input points obtained from a fixed seed are witnesses whenever the recorded pivots are nonzero. For identical sample streams use Python 3.10.12. None of these finite tests supplies continuum estimates.
