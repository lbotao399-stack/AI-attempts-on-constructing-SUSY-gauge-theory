# The complete 512-slab thermal coefficient enclosure

Issue #305, adjoint overlap C14. Li Botao, operator. OpenAI Codex, cluster reduction. Input main 5a620493a0e5f4989ec6ce00855f7a285c111afc. For the coefficient $I$ of the [ordered thermal inverse-square moment](thermal_angular_cubature.md),
$$
 \frac{3394456657246597803}{4503599627370496}
 \le I\le
 \frac{3561018503256631153}{4503599627370496}.
$$
These bounds are strictly inside the 256-slab interval. The ratio of the new to old interval width is exactly $16656184601003335/33071188845717201$.

Both Slurm allocations used 256 cores, the mesh 512, momentum cutoff three and the [reviewed directed C++ source](thermal_coefficient_cubature.cpp), SHA-256 badc00517fc6ecf2c95de72b4ff134829dd11aa2d8dbdef4c93e954401b2fb0b. Job 6159654 finished the radial slabs 0–255 in 9510 seconds and job 6159736 finished 256–511 in 9541 seconds. Both reported COMPLETED, Slurm exit 0:0 and launcher exit zero. The downloaded receipts have SHA-256 9a199e88d481419b3bc2d6db3ebcf0ab2e27c9f51cd94b025ec6246722170fba and 3ed8e7c70a6537169385ae9c1c8183ec8b484ad7aa8e5ff503c54ffcc37065af. Each slab includes its full transverse mesh. From this directory, replay the binary64 endpoints as exact dyadic numbers with

~~~sh
python3 -I -B check_thermal_cubature.py thermal_m256.rows --refinement thermal_m512a.rows --refinement thermal_m512b.rows
~~~

This certificate concerns the ordered weak-coupling coefficient. The unconditioned running massless terminal-source normalization is open.
