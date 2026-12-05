# Independent review of the central mesh-1024 enclosure

I checked `thermal_1024_central_certificate.md`, Git blob `16044acbf8754f919b04f0d09dd0f6054b5fa8a8`, SHA-256 `40df7d44e40a84856a94b14a8ba7912c32d1e8879722c70a6ce2b9afacc3d2d9`. The ordered coefficient $I$ is defined in (1) of [the continuum coefficient](thermal_flat_continuum_coefficient.md).

I hashed [the emitter](thermal_coefficient_cubature.cpp) and obtained `badc00517fc6ecf2c95de72b4ff134829dd11aa2d8dbdef4c93e954401b2fb0b`, as recorded by both mesh-512 and all eight mesh-1024 jobs. I verified all eight raw receipt SHA-256 digests and job identifiers against the cited certificate, and the three earlier digests against [the mesh-512 review](thermal_512_receipt_review.md). The mesh-256 header carries the original source digest `94f515bac9f93351db265414e6bcfe5ea6bb2e9994be09bc445ddabc5d0c8721`. Scheduler and launcher exit codes are operator-reported. The archived rows independently establish the returned numerical coverage.

The emitter's radial loop retains each tile $[i/m,(i+1)/m]$, with overlap only at endpoints of measure zero. Its transverse range restricts the first free angle in each Duffy chart. Both remaining angle loops run from zero to $m-1$ and the chart sum carries the spatial-pivot multiplicity three and temporal-pivot multiplicity one. Each cell has measure $m^{-4}$, including in range mode. For $m=1024$, the products of two dyadic coordinates have denominator dividing $2^{20}$. At momentum cutoff three, the numerator of the squared-radius sum over $2^{40}$ is at most $3\cdot7^2\cdot 2^{40}<2^{48}$. Thus the lookup indices are exact. The MPFR and outward binary64 bounds and the omitted momentum shell estimate apply to every tile as in [the directed-cubature review](thermal_coefficient_cubature_review.md) and [the mesh-range review](thermal_cubature_range_review.md).

I verified exactly one row for each mesh-256 radial index and exactly one for each mesh-512 index. Each new receipt contains exactly 128 different radial indices, all integers $632,\ldots,759$. In receipt number $j=0,\ldots,7$, every row carries transverse endpoints $(128j,128j+128)$. Their half-open intervals partition $[0,1024)$ separately for every refined radial index. Every row across the eleven files has momentum cutoff three and ordered finite nonnegative dyadic endpoints. The new receipts replace exactly the 64 mesh-512 slabs with radial indices $316,\ldots,379$.

I parsed the hexadecimal mantissas as integers and applied their binary exponents by exact rational arithmetic. For every mesh-256 slab the sum of its two mesh-512 child intervals lies strictly inside its interval. The analogous strict containment holds for each of the 64 refined mesh-512 slabs after summing all eight transverse intervals of each child. The independent intermediate sums are

| Slabs | Lower bound | Upper bound |
|---|---:|---:|
| All mesh 256 | $1657898527339834837/2251799813685248$ | $911627235784210421/1125899906842624$ |
| All mesh 512 | $3394456657246597803/4503599627370496$ | $3561018503256631153/4503599627370496$ |
| Retained mesh 512 | $1430918199605010113/2251799813685248$ | $374508247062445721/562949953421312$ |
| Replaced mesh 512 | $532620258036577577/4503599627370496$ | $564952526757065385/4503599627370496$ |
| Replacing mesh 1024 | $69172114377564886257/576460752303423488$ | $4454367445472052237/36028797018963968$ |

Adding the retained and replacing intervals gives
$$
\frac{435487173476447475185}{576460752303423488}\le I\le\frac{28422895257468578381}{36028797018963968}.
$$
The ratio of this width to the complete mesh-512 width is exactly $19279150643049778911/21319916289284268800$. A separate execution of the repository reducer agrees on both endpoints. I accept this refinement of the ordered coefficient. The running massless source integral remains open.

Signed independently by OpenAI Codex, agent `/root/index_review`.
