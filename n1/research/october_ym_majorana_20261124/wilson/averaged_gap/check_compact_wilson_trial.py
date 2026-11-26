"""Finite check of the charged fine Wilson trial on one embedded ball."""

import argparse
import json
import numpy as np


def check_radius(radius):
    step = 1 / radius
    coordinates = np.arange(-radius - 2, radius + 3, dtype=float) * step
    three = np.ogrid[:len(coordinates), :len(coordinates), :len(coordinates)]
    transverse = [coordinates[index] for index in three]
    norm_squared = 0.0
    wilson_squared = 0.0
    kinetic_squared = 0.0
    for first in coordinates:
        sites = [first, *transverse]
        g = 1 - sum(component**2 for component in sites)
        amplitude = np.maximum(g, 0) ** 6
        wilson = 4 * amplitude.astype(complex)
        differences = []
        for axis, (paired, sign) in enumerate(((1, 1), (0, -1), (3, 1), (2, -1))):
            along = sites[axis]
            remaining = 1 - sum(component**2 for i, component in enumerate(sites) if i != axis)
            scale = np.sqrt(np.maximum(remaining, 0))
            safe_scale = np.where(scale > 0, scale, 1)
            conjugate_gradient = sign * 12 * sites[paired]
            transported = []
            for direction in (-1, 1):
                endpoint = along + direction * step
                neighbor = remaining - endpoint**2
                # The concavity of g makes the two endpoint tests exact.
                active = (g > np.sqrt(step)) & (neighbor > np.sqrt(step))
                initial = np.where(active, along / safe_scale, 0)
                final = np.where(active, endpoint / safe_scale, 0)
                integral = (np.arctanh(final) - np.arctanh(initial)) / safe_scale
                phase = np.exp(1j * conjugate_gradient * integral)
                transported.append(phase * np.maximum(neighbor, 0) ** 6)
            backward, forward = transported
            differences.append((forward - backward) / 2)
            wilson -= (forward + backward) / 2
        # xi, gamma_0 xi, gamma_2 xi are pairwise orthogonal.
        kinetic_01 = differences[0] + 1j * differences[1]
        kinetic_23 = differences[2] + 1j * differences[3]
        norm_squared += float(np.sum(amplitude**2))
        wilson_squared += float(np.vdot(wilson, wilson).real)
        kinetic_squared += float(np.vdot(kinetic_01, kinetic_01).real)
        kinetic_squared += float(np.vdot(kinetic_23, kinetic_23).real)
    return {
        "radius": radius,
        "relative_W_times_radius_squared": radius**2 * (wilson_squared / norm_squared) ** 0.5,
        "relative_K_times_radius_squared": radius**2 * (kinetic_squared / norm_squared) ** 0.5,
        "relative_D_times_radius_squared": radius**2 * ((wilson_squared + kinetic_squared) / norm_squared) ** 0.5,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("radii", type=int, nargs="+")
    for value in parser.parse_args().radii:
        print(json.dumps(check_radius(value)), flush=True)
