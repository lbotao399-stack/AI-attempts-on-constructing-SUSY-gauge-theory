"""Compare all six real spin rows and the flat measure with direct 4D Fourier sums."""
from itertools import combinations
from pathlib import Path
import runpy
import subprocess
import sys

import numpy as np

here = Path(__file__).resolve().parent
reference = here.parents[1] / "stage45_ordered_physical_ward_20261128" / "verify_flat_holonomy_finite_part.py"
gamma = runpy.run_path(str(reference))["gamma_matrices"]()
planes = tuple(combinations(range(4), 2))
bivectors = [gamma[i] @ gamma[j] for i, j in planes]


def fourier(period, mass, theta):
    space = np.indices((period,)*3).reshape(3, -1).T
    space = (2*np.pi*space + theta[1:])/period
    time = (2*np.pi*np.arange(period) + theta[0])/period
    angles = np.empty((len(space), period, 4))
    angles[:, :, 0] = time
    angles[:, :, 1:] = space[:, None, :]
    hats = 2*np.sin(angles/2)
    cosines = np.cos(angles/2)
    laplace = np.sum(hats**2, axis=-1)
    positive = laplace > 0
    gauge_log = np.log(laplace[positive]).sum()
    inverse = np.divide(1, laplace, where=positive, out=np.zeros_like(laplace))
    curls = np.zeros((*laplace.shape, 6, 4))
    for index, (i,j) in enumerate(planes):
        common = cosines[:,:,i]*cosines[:,:,j]
        curls[:,:,index,i] = -common*hats[:,:,j]
        curls[:,:,index,j] = common*hats[:,:,i]
    gauge = np.einsum('ktia,ktja,kt->ktij', curls, curls, inverse, optimize=True)
    # The two fields have opposite spatial momentum and opposite color.
    angles[:,:,1:] *= -1
    time_f = (2*np.pi*np.arange(period) + np.pi - theta[0])/period
    angles[:,:,0] = time_f
    scalar = mass + np.sum(1-np.cos(angles), axis=-1)
    sine = np.sin(angles)
    denominator = scalar**2 + np.sum(sine**2, axis=-1)
    fermion_log = np.log(denominator).sum()
    spin = scalar[:,:,None,None] * np.eye(4) - 1j*np.einsum("ktd,dab->ktab",sine,gamma)
    spin /= denominator[:,:,None,None]
    read = []
    for t in (period//3,period//3+1,period//3-1):
        photon = np.einsum('t,ktij->kij',np.exp(1j*time*t)/period,gauge)
        gluino = np.einsum('t,ktab->kab',np.exp(1j*time_f*t)/period,spin)
        values = []
        for sigma in (1,-1):
            projector = (np.eye(4)+sigma*gamma[0])/2
            plane_traces = np.array([[right @ projector @ left for right in bivectors]
                                     for left in bivectors])
            mixed = -sigma*np.einsum('kij,ijab,kba->ij',photon,plane_traces,gluino,
                                      optimize=True).real/2
            values.extend([mixed.sum(), mixed[:3,:].sum()])
        read.append(np.array(values))
    delta=(read[1]-read[2])/2
    return fermion_log-gauge_log, np.array([read[0][0],*delta[:2],read[0][2],*delta[2:]])


if __name__ == '__main__':
    period, mass = 12, -1/2592
    twists = np.array([[.13,.76,.42,.25], [1.7,0.,0.,0.], [np.pi,.17,.09,.3]])
    data = subprocess.check_output(
        [sys.argv[1], str(period), str(mass)],
        input=''.join(' '.join(map(str,row))+'\n' for row in twists), text=True).splitlines()
    compact, harmonic, *values = [np.fromstring(row,sep=' ') for row in data]
    log0, neutral = fourier(period,mass,np.zeros(4))
    np.testing.assert_allclose(compact-harmonic, neutral, atol=3e-13)
    for theta, measured in zip(twists,values):
        log_twist, charged = fourier(period,mass,theta)
        weight = np.exp(2*(log_twist-log0))/period**4
        np.testing.assert_allclose(measured[0],weight,rtol=3e-10)
        np.testing.assert_allclose(measured[1:],(neutral+2*charged)/3,atol=3e-13)
    print('Complete neutral/charged Fourier rows and gauge–Pfaffian density passed.')
