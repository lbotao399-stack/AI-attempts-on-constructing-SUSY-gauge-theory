"""Compare all adjoint rows with literal point propagators and translated forward sources."""
import argparse
import numpy as np

from check_four_origin_ward import literal_channels, original_dirac
from spatial_ward import measure_spatial_average
from ward_origin_orbit import measure_origins, orbit_envelopes, translated_quartets
from wilson_gauge import curvature, geometry, initial


def check_orbit_weights():
    geo = geometry(2)
    sets = translated_quartets(geo)
    channels = np.zeros((8,3,3,2))
    channels[sets[0],0,0,0] = 6.
    channels[sets[1],0,0,0] = -2.
    record = dict(origins=np.arange(8), channels=channels, log_abs_pf=0., sign=-1)
    result = orbit_envelopes([record], geo)
    assert np.allclose(result["four"]/result["vacuum"], [6.,2.], rtol=1e-14)
    assert abs(result["full"]/result["four"].mean() - .5) < 1e-14
    # Normalized conditional means use the signed insertion on a negative field.
    probability = result["four"]/result["four"].sum()
    assert abs(probability @ np.array([-1.,1.]) + .5) < 1e-14
    extreme = dict(record, channels=np.full_like(channels,1e308))
    result = orbit_envelopes([extreme], geo)
    assert np.isfinite(result["four"]).all() and result["full"] == result["four"].mean()
    cancel = dict(record, channels=np.zeros_like(channels))
    cancel["channels"][:,0,0,0] = [-2**60,2**60,-39,-22,-35,2**60,17,-2**60]
    result = orbit_envelopes([cancel], geo)
    assert np.allclose(result["four"]/result["vacuum"], [5/4,37/2], rtol=1e-14)
    assert abs(result["full"]/result["vacuum"] - 79/8) < 1e-14
    assert abs(result["full"]/result["four"].mean() - 1) < 1e-14
    # Multiply the Pfaffian by its insertion in log units before exponentiating.
    vacuum = dict(record, channels=np.zeros_like(channels), log_abs_pf=-40.)
    extreme["log_abs_pf"] = -750.
    pair = orbit_envelopes([vacuum, extreme], geo)
    expected = np.exp(-710. + np.log(1e308))
    assert abs(pair["full"]/pair["vacuum"] - (1+expected)) < 1e-13
    try:
        orbit_envelopes([dict(record,log_abs_pf=np.nan)], geo)
    except ValueError:
        pass
    else:
        raise AssertionError("Invalid log Pfaffian accepted")


def main():
    check_orbit_weights()
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pilot-side", action="store_true",
                        help="Also compare adjoint and forward solutions on the production 6^4 lattice")
    sides = (2, 4, 6) if parser.parse_args().pilot_side else (2, 4)
    for side in sides:
        geo = geometry(side)
        u = initial(side, np.random.default_rng(620000 + side), True)
        quartets = translated_quartets(geo)
        assert quartets.shape == (side**3//4, 4)
        assert sorted(quartets.ravel()) == list(range(side**3))
        field = curvature(u, geo)[0]
        records = []
        worst = 0.
        for mass in ((-.875, -.75, .125) if side < 6 else (-.875,)):
            record = measure_origins(u, geo, mass)
            records.append(record)
            sites = record["origins"]
            if side == 2:
                full = np.linalg.inv(original_dirac(u, geo, mass).toarray())
                reference = [literal_channels(field, full[:, 12*y:12*(y+1)], geo, y) for y in sites]
                worst = max(worst, np.max(abs(reference-record["channels"])))
            for group in (quartets[0], quartets[-1], np.arange(len(sites))):
                forward = measure_spatial_average(u, geo, mass, sites[group])
                worst = max(worst, np.max(abs(record["channels"][group].mean(axis=0)-forward["channels"])))
                assert forward["sign"] == record["sign"] and forward["log_abs_pf"] == record["log_abs_pf"]
            assert record["source_residual"] < 1e-10
        assert worst < 2e-11
        envelopes = orbit_envelopes(records, geo)
        assert envelopes["vacuum"] <= envelopes["full"] + 1e-13
        assert envelopes["full"] <= envelopes["four"].mean() + 1e-13
        shifted = np.roll(u.reshape((side,)*4+(4,4)), 1, axis=2).reshape(u.shape)
        translated = measure_origins(shifted, geo, records[0]["m"])
        expected = np.roll(records[0]["channels"].reshape((side,)*3+(3,3,2)), 1, axis=1)
        mismatch = np.max(abs(translated["channels"] - expected.reshape(-1,3,3,2)))
        assert mismatch < 2e-11 and translated["sign"] == records[0]["sign"]
        print(f"Side {side}, {len(sites)} resolved origins, maximum channel error {worst:.6g}, translation {mismatch:.6g}")
    assert list(translated_quartets(geometry(6))[0]) == [0,21,111,126]
    assert len(translated_quartets(geometry(6))) == 54


if __name__ == "__main__":
    main()
