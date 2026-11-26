"""Check the eight precontracted sources against independent literal point propagators."""
import numpy as np

from check_four_origin_ward import literal_channels, original_dirac
from spatial_ward import measure_spatial_average
from ward_sample import measure
from wilson_gauge import curvature, geometry, initial


def main():
    side = 2
    geo = geometry(side)
    u = initial(side, np.random.default_rng(603001), True)
    origins = np.flatnonzero(geo[0][:, 0] == 0)
    field = curvature(u, geo)[0]
    for mass in (-0.875, -0.75, 0.0, 0.125):
        d = original_dirac(u, geo, mass).toarray()
        inverse = np.linalg.inv(d)
        references = [literal_channels(field, inverse[:, 12*y:12*(y+1)], geo, y) for y in origins]
        computed = measure_spatial_average(u, geo, mass, origins)
        mismatch = np.max(abs(np.mean(references, axis=0) - computed["channels"]))
        assert mismatch < 2e-11 and computed["source_residual"] < 1e-11
        single = measure(u, geo, mass)
        assert single["sign"] == computed["sign"] and single["log_abs_pf"] == computed["log_abs_pf"]
        for origin in (0, 1):
            one = measure_spatial_average(u, geo, mass, (origin,))
            assert np.max(abs(np.asarray(one["channels"]) - references[origin])) < 2e-11
        print(f"{mass}: all 8 sources on side 2, largest channel discrepancy {mismatch:.4g}")
    side = 4
    geo = geometry(side)
    u = initial(side, np.random.default_rng(603002), True)
    all_sites = np.flatnonzero(geo[0][:, 0] == 0)
    shifted = np.roll(u.reshape((side,)*4+(4, 4)), 1, axis=2).reshape(u.shape)
    original = measure_spatial_average(u, geo, -0.875, all_sites)
    translation = measure_spatial_average(shifted, geo, -0.875, all_sites)
    error = np.max(abs(np.asarray(original["channels"]) - translation["channels"]))
    assert error < 2e-11 and original["sign"] == translation["sign"]
    print(f"All 64 sources on side 4, largest spatial-translation discrepancy {error:.4g}")


if __name__ == "__main__":
    main()
