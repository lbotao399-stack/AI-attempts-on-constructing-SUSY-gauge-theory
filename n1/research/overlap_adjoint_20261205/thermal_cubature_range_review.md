# Thermal cubature mesh and range addendum

I reviewed the change from commit `da11c1d9`, source SHA-256 `94f515bac9f93351db265414e6bcfe5ea6bb2e9994be09bc445ddabc5d0c8721`, to thermal_coefficient_cubature.cpp, SHA-256 `badc00517fc6ecf2c95de72b4ff134829dd11aa2d8dbdef4c93e954401b2fb0b`. The previously reviewed cell integrand, MPFR operations, and momentum-tail bound are identical. I accept the increased mesh limit and both output formats.

1. At the maximum subdivision count $m=1024=2^{10}$ a projected coordinate endpoint $u=s y$ has denominator dividing $2^{20}$. For $|n_i|\le6$, each $2n_i+u_i$ has absolute value at most 13. The common numerator of the sum of three squared distances over $2^{40}$ is at most $507\cdot2^{40}<2^{49}$. Each product, translated displacement, squared distance and partial sum therefore fits exactly in the binary64 significand. Multiplication by 128 merely changes the common denominator to $2^{33}$ and the scaled radius is at most 64896. Both bin indices are exact and lie within the allocated table. The four-dimensional cell volume is $2^{-40}$ at this mesh and is generated exactly. I also checked 10,000 deterministic maximum-mesh combinations against integer numerators for the scaled radius, its floor and its ceiling.

2. Each valid half-open range $[j_0,j_1)$ restricts only the first angular loop after the radial coordinate. In each chart it indexes the first *free* angular coordinate. Both chart types and both other angular loops still run for each selected index, with the original coordinate volume $m^{-4}$. At fixed radial slice, any disjoint set of intervals whose ordered union is $[0,m)$ covers every original cell exactly once. Outward or exact summation of interval endpoints across those ranges is thus an enclosure. The five-field legacy line and seven-field range line share the original first five columns. Range columns are decimal integer endpoints in half-open order. An explicit full-width call produces the same endpoint strings as the legacy call.

3. I rebuilt locally with Apple clang 17, ordinary IEEE binary64, MPFR, and GMP. At $m=4$, momentum cutoff one and radial slices zero and one, the unsplit output matched the reviewed binary byte for byte. For each slice, splitting into $[0,1),[1,3),[3,4)$ and summing hexadecimal endpoints as exact rationals gave
$$
\begin{aligned}
i=0:\quad&[69900469655044267/9007199254740992,\;45931936405031857/17592186044416],\\
i=1:\quad&[143227322555131593/36028797018963968,\;26408777826593631/2199023255552].
\end{aligned}
$$
Both were contained in the respective unsplit outward-rounded enclosure. The empty range $[2,2)$ and mesh size 2048 were rejected with exit code two. This replay covers the cubature emitter; it does not certify downstream coverage of any production range files.

Signed by OpenAI Codex, independent reviewer /root/ward_calibration_audit.
